(in-package #:sat-backend-cdcl/tests)

;;; 0.4.0: the CDCL model (sat-backend-cdcl/spec, tests/spec/cdcl-spec.lisp).
;;;
;;; - A traced run (CDCL-BACKEND :TRACE-HOOK) is replayed on the model's CLOS
;;;   class event by event: each event must be an enabled action of the model,
;;;   and every invariant must hold after it (learnt clauses follow from the
;;;   input, the trail is consistent, each reason was unit, the learnt clause
;;;   is unit after the backjump, SAT only with every input clause true, UNSAT
;;;   only at level 0 on an unsatisfiable input). Between a conflict and its
;;;   learnt clause the model runs its own 1UIP resolution (ANALYSE); the
;;;   solver's clause must be that clause or a minimised subset of it.
;;; - At every decision the solver's own watch lists are checked: each clause
;;;   of two or more literals is watched on its literals 0 and 1, and a clause
;;;   with a false watch whose falsification has been propagated has a true
;;;   literal.
;;; - Frozen runs (tests/fixtures/traces/*.itf.json, ITF of the model's states)
;;;   replay on the model (CLOS-DRIVER) and on the solver: the same formula,
;;;   with the run's decisions forced through ORDER and PHASE, must give the
;;;   same actions with the same arguments.
;;; - With quint on PATH: the golden text typechecks and simulations keep the
;;;   invariants and replay on the CLOS class. The bounded TLC check is in the
;;;   README. FREEZE-CDCL-SPEC rewrites the golden text and the frozen runs.

(defun cdcl-spec-module ()
  (spec-protocol:find-spec 'sat-backend-cdcl/spec:cdcl-spec))

(defun model-golden-path ()
  (asdf:system-relative-pathname "sat-backend-cdcl" "tests/spec/cdcl.qnt"))

(defun model-traces-directory ()
  (asdf:system-relative-pathname "sat-backend-cdcl" "tests/fixtures/traces/"))

(defun model-trace-files ()
  (sort (directory (merge-pathnames "cdcl-*.itf.json" (model-traces-directory)))
        #'string< :key #'namestring))

(defun ints->set (literals) (apply #'spec-protocol:make-set literals))

(defun clauses->set (clauses)
  (apply #'spec-protocol:make-set (mapcar #'ints->set clauses)))

;;; The event -> model mapping, the frozen runs and their re-run are public
;;; since 0.5.0: sat-backend-cdcl/model (src/model.lisp). Here: the watch
;;; check (solver internals) on top.

(defun traced-run (clauses nvars &key parameters order phase)
  "MODEL:TRACED-RUN, checking the watches at every decision. Returns (values
events sat watch-failures)."
  (let ((watch-failures 0))
    (multiple-value-bind (events sat)
        (model:traced-run clauses nvars
                          :parameters parameters :order order :phase phase
                          :hook (lambda (event &rest args)
                                  (declare (ignore args))
                                  (when (and (eq event :decide)
                                             (not (watches-ok-p sat-backend-cdcl::*traced-solver*)))
                                    (incf watch-failures))))
      (values events sat watch-failures))))

(defun watches-ok-p (s)
  "The two-watched-literal invariant on solver S at a decision (the decision's
own literal is the one assignment not propagated yet)."
  (let* ((clauses (sat-backend-cdcl::s-clauses s))
         (watches (sat-backend-cdcl::s-watches s))
         (wfill (sat-backend-cdcl::s-wfill s))
         (lval (sat-backend-cdcl::s-lval s))
         (trail (sat-backend-cdcl::s-trail s))
         (qhead (sat-backend-cdcl::s-qhead s))
         (processed (make-hash-table)))
    ;; literal code -> T once its negation's watch list has been visited
    (loop for i from 0 below qhead
          do (setf (gethash (logxor (aref trail i) 1) processed) t))
    (flet ((watched-p (literal id)
             (let ((ws (svref watches literal)))
               (loop for j from 0 below (aref wfill literal) by 2
                     thereis (or (= (aref ws j) id) (= (aref ws j) (lognot id)))))))
      (loop for id from 0 below (sat-backend-cdcl::s-nclauses s)
            for c = (svref clauses id)
            always (or (< (length c) 2)
                       (loop for l across c thereis (find (logxor l 1) c))   ; tautology: not watched
                       (and (watched-p (aref c 0) id)
                            (watched-p (aref c 1) id)
                            (or (loop for l across c thereis (= 1 (aref lval l)))
                                (notany (lambda (w) (and (= -1 (aref lval w)) (gethash w processed)))
                                        (list (aref c 0) (aref c 1))))))))))

(defun solver-run-ok-p (clauses nvars &rest keys)
  "Run, replay on the model; T when every event was accepted, the watches
held and the answers agree."
  (multiple-value-bind (events sat watch-failures) (apply #'traced-run clauses nvars keys)
    (let ((model (model:check-traced-run clauses nvars events)))
      (and (zerop watch-failures)
           (eq (model:model-answer model) (if sat :sat :unsat))))))

(defun frozen-run-instance (seed nvars nclauses)
  (random-3sat (make-rng seed) nvars nclauses))

(defun freeze-cdcl-spec ()
  "Write the golden Quint text and the frozen runs."
  (with-open-file (out (model-golden-path) :direction :output :if-exists :supersede
                                           :external-format :utf-8)
    (write-string (spec-backend-quint:emit-to-string (cdcl-spec-module)) out))
  (ensure-directories-exist (model-traces-directory))
  (loop for (name seed nvars nclauses parameters) in model:*frozen-runs*
        do (let* ((clauses (frozen-run-instance seed nvars nclauses))
                  (events (traced-run clauses nvars :parameters parameters)))
             (spec-protocol.itf:write-itf
              (model:states->itf (nth-value 1 (model:replay-on-model clauses nvars events)))
              (model:frozen-run-file name)))))

;;; ------------------------------------------------------------------ tests

(deftest model-golden-qnt
  (ok (string= (uiop:read-file-string (model-golden-path) :external-format :utf-8)
               (spec-backend-quint:emit-to-string (cdcl-spec-module)))
      "tests/spec/cdcl.qnt is the DEFSPEC's emission (FREEZE-CDCL-SPEC)"))

;; random 3-SAT around the threshold (both answers) and a pigeonhole, on
;; every named configuration
(deftest model-traced-runs
  (loop for (label . parameters) in *configurations*
        do (let ((rng (make-rng 615)))
             (ok (loop repeat 40
                       for nvars = (+ 4 (rng-int rng 4))
                       for clauses = (random-3sat rng nvars (round (* 4.3 nvars)))
                       always (solver-run-ok-p clauses nvars :parameters parameters))
                 (format nil "~a: random 3-SAT" label))
             (multiple-value-bind (clauses n) (pigeonhole 4 3)
               (ok (solver-run-ok-p clauses n :parameters parameters)
                   (format nil "~a: pigeonhole 4/3" label))))))

(deftest model-traced-edge-cases
  (ok (solver-run-ok-p '(()) 1) "the empty clause")
  (ok (solver-run-ok-p '((1) (-1)) 1) "contradicting units")
  (ok (solver-run-ok-p '((1) (-1 2) (-2 3)) 3) "units only, level 0")
  (ok (solver-run-ok-p '((1 -1) (2 3)) 3) "a tautology")
  (ok (solver-run-ok-p '() 2) "no clause"))

(deftest model-broken-solver-is-caught
  ;; A hook that reports a decision of an assigned literal: the model refuses it.
  (let ((clauses '((1 2) (-1 3) (-2 -3))))
    (multiple-value-bind (events) (traced-run clauses 3)
      (let ((bad (append events (list '(:decide 1 9)))))
        (ok (signals (model:replay-on-model clauses 3 bad) 'spec-protocol:spec-action-disabled))))
    (multiple-value-bind (events) (traced-run '((1 2 3) (1 2 -3) (1 -2) (-1 3) (-1 -3)) 3)
      (let ((bad (mapcar (lambda (e) (if (eq (first e) :learn) (list :learn '(1 2 3) 3) e)) events)))
        (ok (signals (model:replay-on-model '((1 2 3) (1 2 -3) (1 -2) (-1 3) (-1 -3)) 3 bad)
                     'spec-protocol:spec-error)
            "a learnt clause that is not the 1UIP clause or a subset of it")))))

(deftest model-frozen-runs
  (let ((files (model-trace-files)))
    (ok (= (length model:*frozen-runs*) (length files)) "one file per frozen run")
    (loop for (name seed nvars nclauses parameters) in model:*frozen-runs*
          for clauses = (frozen-run-instance seed nvars nclauses)
          for file = (merge-pathnames (format nil "cdcl-~a.itf.json" name) (model-traces-directory))
          for trace = (spec-protocol.itf:read-itf file)
          do (ok (eq :ok (nth-value 1 (spec-protocol.mbt:replay-trace
                                       (spec-protocol.mbt:make-clos-driver
                                        'sat-backend-cdcl/spec:cdcl-spec
                                        :consts (let ((s (first (spec-protocol.itf:trace-states trace))))
                                                  `((sat-backend-cdcl/spec::vars
                                                     . ,(ints->set (loop for v from 1 to nvars collect v)))
                                                    (sat-backend-cdcl/spec::formulas
                                                     . ,(spec-protocol:make-set (spec-protocol.itf:state-value s "clauses")))
                                                    (sat-backend-cdcl/spec::max-learned . ,most-positive-fixnum))))
                                       trace)))
                 (format nil "~a: the model follows it" name))
             (ok (spec-protocol:spec-equal (clauses->set clauses)
                                           (spec-protocol.itf:state-value
                                            (first (spec-protocol.itf:trace-states trace)) "clauses"))
                 (format nil "~a: its formula" name))
             (ok (model:steps-equal (model:trace-steps trace) (model:rerun-frozen trace clauses nvars parameters))
                 (format nil "~a: the solver repeats it" name)))
    (let ((actions (remove-duplicates
                    (loop for file in files
                          append (mapcar #'spec-protocol.itf:state-action-taken
                                         (spec-protocol.itf:trace-states (spec-protocol.itf:read-itf file))))
                    :test #'equal)))
      (ok (subsetp '("decide" "propagate" "detectConflict" "analyse" "learn" "backjump"
                     "restart" "forget" "answerSat")
                   actions :test #'string=)
          "every action occurs"))))

(deftest model-quint
  (if (not (spec-backend-quint:quint-available-p))
      (skip "quint is not on PATH")
      (progn
        (ok (eq :ok (spec-protocol:result-status (spec-protocol:typecheck 'sat-backend-cdcl/spec:cdcl-spec))))
        (let ((result (spec-protocol:simulate 'sat-backend-cdcl/spec:cdcl-spec
                                              :invariants :all :seed 615 :n-traces 4
                                              :max-samples 4 :max-steps 40)))
          (ok (eq :ok (spec-protocol:result-status result)) "no invariant violated")
          (ok (= 4 (length (spec-protocol.mbt:replay-traces
                            (spec-protocol.mbt:make-clos-driver 'sat-backend-cdcl/spec:cdcl-spec)
                            (spec-protocol:result-traces result))))
              "the CLOS projection follows them")))))

(deftest trace-hook-changes-nothing
  (ok (null (cdcl-backend-trace-hook (cdcl))) "off by default")
  (ok (signals (make-instance 'cdcl-backend :trace-hook 'print) 'type-error) "a function or NIL")
  (let ((rng (make-rng 6)))
    (ok (loop repeat 30
              for nvars = (+ 5 (rng-int rng 6))
              for cnf = (clauses->cnf (random-3sat rng nvars (round (* 4.3 nvars))) nvars)
              always (let ((plain (cdcl))
                           (traced (cdcl :trace-hook (lambda (&rest event) (declare (ignore event))))))
                       (and (equal (multiple-value-list (backend-solve plain cnf))
                                   (multiple-value-list (backend-solve traced cnf)))
                            (equal (cdcl-backend-statistics plain) (cdcl-backend-statistics traced)))))
        "the same answers and statistics")))

;;; 0.5.0 (sat-backend-cdcl#9): the public entry points
(deftest model-public-api
  (multiple-value-bind (clauses n) (pigeonhole 3 2)
    (let* ((events (model:traced-run clauses n))
           (model (model:check-traced-run clauses n events)))
      (ok (eq :unsat (model:model-answer model)) "check-traced-run: the model, UNSAT")
      (ok (signals (model:check-traced-run clauses n (append events (list '(:decide 1 9))))
                   'spec-protocol:spec-action-disabled)
          "a refused event signals")))
  (let ((model:*max-model-variables* 4))
    (ok (signals (model:check-traced-run '((1 2 3 4 5)) 5 '()) 'model:cdcl-model-too-large)
        "above the limit")
    (ok (handler-bind ((model:cdcl-model-too-large #'continue))
          (model:check-traced-run '((1 2 3 4 5)) 5 (model:traced-run '((1 2 3 4 5)) 5)))
        "CONTINUE replays anyway"))
  (ok (= (length model:*frozen-runs*) (length (model:frozen-run-files))))
  (ok (every (lambda (run) (eq :ok (model:replay-frozen-run (first run)))) model:*frozen-runs*)
      "replay-frozen-run: every frozen run on the model's class")
  (destructuring-bind (name seed nvars nclauses parameters) (first model:*frozen-runs*)
    (let ((trace (model:read-frozen-run name)))
      (ok (model:steps-equal (model:trace-steps trace)
                             (model:rerun-frozen trace (random-3sat (make-rng seed) nvars nclauses)
                                                 nvars parameters))
          "rerun-frozen repeats it")
      (ok (eq :ok (nth-value 1 (spec-protocol.mbt:replay-trace
                                (spec-protocol.mbt:make-clos-driver
                                 'sat-backend-cdcl/spec:cdcl-spec :consts (model:trace-consts trace nvars))
                                trace)))
          "trace-consts"))))
