(in-package #:sat-backend-cdcl/tests)

;;; 0.3.0 DRAT proofs (sat-backend-cdcl#5; sat-protocol 0.4's proof sink).
;;; Every proof is checked with sat-protocol/conformance's checker, which is
;;; written apart from this backend. Learnt clauses, deletions (reductions),
;;; the empty clause, the final-conflict clause and stateful session records
;;; are all covered, in several configurations.

(defun check-record (r)
  (sat-protocol/conformance:check-proof-record r))

(defun records-ok-p (collector)
  "Every record of COLLECTOR checks: (values ok sat unsat deletions)."
  (let ((ok t) (sat 0) (unsat 0) (deletions 0))
    (dolist (r (proof-records collector))
      (unless (check-record r) (setf ok nil))
      (case (proof-record-status r)
        (:sat (incf sat))
        (:unsat (incf unsat)))
      (incf deletions (count :delete (proof-record-lines r) :key #'car)))
    (values ok sat unsat deletions)))

(deftest proof-feature
  (ok (equal '(:proof) (backend-features (cdcl))) "CDCL-BACKEND logs proofs")
  (dolist (name '("default" "stress"))
    (let ((results (sat-protocol/conformance:run-proof-checks (configured name))))
      (ok (and results (every (lambda (r) (eq r :passed)) results))
          (format nil "~A: every conformance proof check runs and passes (~D)"
                  name (length results))))))

(deftest proof-unsat-instances
  ;; Pigeonhole and the hidden-core family: each refutation ends with the
  ;; empty clause and checks.
  (dolist (name '("default" "no-min" "basic-min" "small-reduce" "stress"))
    (dolist (instance (list (multiple-value-list (pigeonhole 5 4))
                            (multiple-value-list (pigeonhole 6 5))
                            (multiple-value-bind (clauses n)
                                (hidden-core-instance (make-rng 77) :noise-vars 30 :noise-clauses 120
                                                                    :pigeons 5 :holes 4)
                              (list clauses n))))
      (destructuring-bind (clauses n) instance
        (let ((c (make-proof-collector)))
          (ok (null (nth-value 1 (solve (clauses->cnf clauses n) :backend (configured name) :proof c)))
              (format nil "~A, ~D vars: UNSAT" name n))
          (let* ((r (car (last (proof-records c))))
                 (lines (proof-record-lines r)))
            (ok (equal '(:add) (car (last lines))) "ends with the empty clause")
            (ok (eq t (sat-protocol/conformance:check-unsat-proof clauses lines))
                (format nil "~A, ~D vars: ~D lines check" name n (length lines)))))))))

(deftest proof-deletions
  ;; A small reduction schedule deletes learnt clauses; the proof says so
  ;; and still checks.
  (multiple-value-bind (clauses n) (pigeonhole 7 6)
    (let ((c (make-proof-collector))
          (backend (configured "small-reduce")))
      (solve (clauses->cnf clauses n) :backend backend :proof c)
      (multiple-value-bind (ok sat unsat deletions) (records-ok-p c)
        (declare (ignore sat))
        (ok (and ok (= 1 unsat)) "PHP(7,6): the proof checks")
        (ok (= deletions (stats backend :deleted-clauses))
            (format nil "one deletion line per deleted clause (~D)" deletions))
        (ok (plusp deletions))))))

(deftest proof-random-3sat-seeds
  ;; Random 3-SAT near the threshold: every answer is a checked model or a
  ;; checked proof; odd seeds add assumptions, every fourth asks for the
  ;; final conflict.
  (let ((sat 0) (unsat 0) (bad '()))
    (dotimes (seed 300)
      (let* ((rng (make-rng (+ 9000 seed)))
             (clauses (random-3sat rng 20 86))
             (assumptions (and (oddp seed)
                               (loop repeat 4 collect (let ((v (1+ (rng-int rng 20))))
                                                        (if (zerop (rng-int rng 2)) v (- v))))))
             (backend (configured (if (zerop (mod seed 3)) "stress" "default")))
             (c (make-proof-collector)))
        (if (zerop (mod seed 4))
            (unsat-core (clauses->cnf clauses 20) :backend backend :minimal nil
                                                  :assumptions (mapcar #'lit-formula assumptions)
                                                  :proof c)
            (solve (clauses->cnf clauses 20) :backend backend
                                             :assumptions (mapcar #'lit-formula assumptions)
                                             :proof c))
        (multiple-value-bind (ok s u) (records-ok-p c)
          (unless ok (push seed bad))
          (incf sat s)
          (incf unsat u))))
    (ok (null bad) (format nil "300 seeds: every record checks~@[ (failed: ~S)~]" bad))
    (ok (and (> sat 50) (> unsat 50)) (format nil "both outcomes: ~D SAT, ~D UNSAT" sat unsat))))

(deftest proof-final-conflict
  ;; Under assumptions the proof ends with the clause of the negated core.
  (let ((c (make-proof-collector)))
    (multiple-value-bind (core unsat)
        (backend-final-conflict (cdcl) (clauses->cnf '((-1 2) (-2 3) (4 5)) 5) '(4 1 -3))
      (ok (and unsat (equal '(1 -3) core)) "the core, no sink"))
    (unsat-core (clauses->cnf '((-1 2) (-2 3) (4 5)) 5)
                :backend (cdcl) :minimal nil
                :assumptions (mapcar #'lit-formula '(4 1 -3)) :proof c)
    (let ((r (car (last (proof-records c)))))
      (ok (equal '(1 -3) (proof-record-core r)))
      (ok (equal '(:add -1 3) (car (last (proof-record-lines r))))
          "the last line: the negated core")
      (ok (check-record r)))
    ;; An assumption false at level 0, and A with -A.
    (dolist (case '((((1)) (-1) (1)) (() (2 -2) (-2 2))))
      (destructuring-bind (clauses assumptions last) case
        (let ((c (make-proof-collector)))
          (solve (clauses->cnf clauses 2) :backend (cdcl)
                                          :assumptions (mapcar #'lit-formula assumptions) :proof c)
          (let ((r (car (last (proof-records c)))))
            (ok (eq :unsat (proof-record-status r)))
            (ok (equal (cons :add last) (car (last (proof-record-lines r))))
                (format nil "~S under ~S: ends with ~S" clauses assumptions last))
            (ok (check-record r))))))))

(deftest proof-no-change-to-search
  ;; A sink changes nothing in the search: same answers, same statistics.
  (dolist (name '("default" "stress"))
    (dotimes (seed 20)
      (let ((clauses (random-3sat (make-rng (+ 4400 seed)) 30 128))
            (a (configured name))
            (b (configured name)))
        (let ((plain (multiple-value-list (backend-solve a (clauses->cnf clauses 30))))
              (logged (let ((*proof-sink* (make-proof-collector)))
                        (multiple-value-list (backend-solve b (clauses->cnf clauses 30))))))
          (unless (and (equal plain logged)
                       (equal (cdcl-backend-statistics a) (cdcl-backend-statistics b)))
            (ok nil (format nil "~A seed ~D: the sink changed the search" name seed))))))
    (ok t (format nil "~A: 20 searches, answers and statistics unchanged" name))))

(deftest proof-session-records
  ;; A long stateful session: clauses arrive in batches, calls under random
  ;; assumptions, reductions across calls; every cumulative record checks.
  (dolist (name '("default" "small-reduce" "stress"))
    (let ((rng (make-rng 6060))
          (c (make-proof-collector)))
      (with-sat-session (s :backend (configured name) :proof c)
        (session-add-variables s 40)
        (dotimes (step 30)
          (session-add-clauses s (random-3sat rng 40 6))
          (session-solve s :assumptions (loop repeat 3
                                              collect (let ((v (1+ (rng-int rng 40))))
                                                        (if (zerop (rng-int rng 2)) v (- v)))))
          (when (zerop (mod step 5))
            (session-unsat-core s :minimal t))))
      (multiple-value-bind (ok sat unsat deletions) (records-ok-p c)
        (ok ok (format nil "~A: ~D SAT and ~D UNSAT records check (~D deletion lines)"
                       name sat unsat deletions))
        (ok (plusp unsat) "some calls are UNSAT")))))

;;; ----------------------------------------------- drat-trim (optional)
;;; Runs only when drat-trim is on PATH or in $SAT_DRAT_TRIM.

(defun find-drat-trim ()
  (let ((explicit (uiop:getenv "SAT_DRAT_TRIM")))
    (if (and explicit (plusp (length explicit)))
        (probe-file explicit)
        (loop for dir in (uiop:split-string (or (uiop:getenv "PATH") "")
                                            :separator (if (uiop:os-windows-p) ";" ":"))
              for path = (and (plusp (length dir))
                              (probe-file (merge-pathnames "drat-trim"
                                                           (uiop:ensure-directory-pathname dir))))
              when path return path))))

(defun drat-trim-verifies-p (program record)
  "Run drat-trim on RECORD's problem and proof: true when it says VERIFIED."
  (uiop:with-temporary-file (:pathname cnf-path :type "cnf")
    (uiop:with-temporary-file (:pathname drat-path :type "drat")
      (with-open-file (out cnf-path :direction :output :if-exists :supersede)
        (write-dimacs (proof-record-problem record) out))
      (with-open-file (out drat-path :direction :output :if-exists :supersede)
        (write-drat record out))
      (multiple-value-bind (code output)
          (stack-process:run (list (namestring program) (namestring cnf-path) (namestring drat-path))
                             :output :string :error-output nil :timeout 120)
        (and (eql code 0) (search "s VERIFIED" output) t)))))

(deftest drat-trim-cross-check
  (let ((program (find-drat-trim)))
    (if (null program)
        (skip "drat-trim not found (PATH or $SAT_DRAT_TRIM)")
        (let ((cases '()))
          (flet ((last-unsat (label thunk)
                   (let ((c (make-proof-collector)))
                     (funcall thunk c)
                     (push (cons label (find :unsat (reverse (proof-records c))
                                             :key #'proof-record-status))
                           cases))))
            (multiple-value-bind (clauses n) (pigeonhole 6 5)
              (last-unsat "PHP(6,5)"
                          (lambda (c) (solve (clauses->cnf clauses n) :backend (cdcl) :proof c))))
            (multiple-value-bind (clauses n) (pigeonhole 7 6)
              (last-unsat "PHP(7,6), deletions"
                          (lambda (c) (solve (clauses->cnf clauses n)
                                             :backend (configured "small-reduce") :proof c))))
            (multiple-value-bind (clauses n)
                (hidden-core-instance (make-rng 77) :noise-vars 60 :noise-clauses 250)
              (last-unsat "hidden core"
                          (lambda (c) (solve (clauses->cnf clauses n) :backend (cdcl) :proof c))))
            (last-unsat "under assumptions"
                        (lambda (c)
                          (solve (clauses->cnf '((-1 2) (-2 3) (4 5)) 5) :backend (cdcl)
                                 :assumptions (mapcar #'lit-formula '(4 1 -3)) :proof c)))
            (last-unsat "stateful session"
                        (lambda (c)
                          (let ((rng (make-rng 6060)))
                            (with-sat-session (s :backend (configured "stress") :proof c)
                              (session-add-variables s 40)
                              (dotimes (step 30)
                                (session-add-clauses s (random-3sat rng 40 6))
                                (session-solve s :assumptions
                                               (loop repeat 3
                                                     collect (let ((v (1+ (rng-int rng 40))))
                                                               (if (zerop (rng-int rng 2)) v (- v)))))))))))
          (loop for (label . r) in (reverse cases)
                do (ok (and r (drat-trim-verifies-p program r))
                       (format nil "~A: drat-trim verifies the proof" label)))))))
