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

;;; --------------------------------------------------------- traced runs

(defun traced-run (clauses nvars &key parameters order phase)
  "Solve CLAUSES (over 1..NVARS) on a CDCL-BACKEND with PARAMETERS and a trace
hook. Returns (values events sat watch-failures): EVENTS in order, each
(event . args); WATCH-FAILURES the decisions at which the watch check failed."
  (let* ((events '())
         (watch-failures 0)
         (backend (apply #'make-instance 'cdcl-backend
                         :trace-hook (lambda (event &rest args)
                                       (when (and (eq event :decide)
                                                  (not (watches-ok-p sat-backend-cdcl::*traced-solver*)))
                                         (incf watch-failures))
                                       (push (cons event args) events))
                         parameters))
         (sat (nth-value 1 (backend-solve backend (clauses->cnf clauses nvars)
                                          :order order :phase phase))))
    (values (nreverse events) sat watch-failures)))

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

;;; ------------------------------------------------------ events -> model

(defun model-instance (clauses nvars)
  (make-instance (spec-protocol::%class-name (cdcl-spec-module))
                 :vars (ints->set (loop for v from 1 to nvars collect v))
                 :formulas (spec-protocol:make-set (clauses->set clauses))
                 :max-learned most-positive-fixnum))

(defun apply-model (model action &rest args)
  "Apply ACTION to MODEL; a disabled action or a broken invariant signals."
  (let ((spec-protocol:*check-invariants* t))
    (apply #'spec-protocol:apply-action model action args)))

(defun model-var (model var)
  (spec-protocol:spec-state-get model var))

(defun events->steps (events)
  "The model actions of EVENTS: a list of (action . args), args as the model
takes them. ANALYSE steps are not listed (the model derives them)."
  (loop for (event . args) in events
        append (ecase event
                 (:propagate (destructuring-bind (l reason level) args
                               (declare (ignore level))
                               `((sat-backend-cdcl/spec::propagate ,(ints->set reason) ,l))))
                 (:decide `((sat-backend-cdcl/spec::decide ,(first args))))
                 (:conflict `((sat-backend-cdcl/spec::detect-conflict ,(ints->set (first args)))))
                 (:learn `((sat-backend-cdcl/spec::learn ,(ints->set (first args)))))
                 (:backjump `((sat-backend-cdcl/spec::backjump)))
                 (:restart `((sat-backend-cdcl/spec::restart)))
                 (:forget `((sat-backend-cdcl/spec::forget ,(ints->set (first args)))))
                 (:answer (if (eq (first args) :sat) `((sat-backend-cdcl/spec::answer-sat)) '())))))

(defun replay-on-model (clauses nvars events)
  "Replay EVENTS on a fresh model of CLAUSES. Returns (values model states),
STATES the model after start and after each action as (action args . alist),
for freezing. Signals on a disabled action or a broken invariant."
  (let* ((model (model-instance clauses nvars))
         (learnt-copies (make-hash-table :test #'equal))
         (states '()))
    (flet ((record (action args)
             (push (list* action args (spec-protocol:spec-state-alist model)) states))
           (run (action &rest args)
             (apply #'apply-model model action args)))
      (run 'sat-backend-cdcl/spec::start (clauses->set clauses))
      (record "init" '())
      (dolist (step (events->steps events))
        (destructuring-bind (action . args) step
          (case action
            (sat-backend-cdcl/spec::learn
             ;; the model's own 1UIP resolution first
             (loop while (handler-case (progn (run 'sat-backend-cdcl/spec::analyse)
                                              (record "analyse" '())
                                              t)
                           (spec-protocol:spec-action-disabled () nil)))
             (incf (gethash (sort (copy-list (spec-protocol:set-elements (first args))) #'<)
                            learnt-copies 0))
             (run action (first args)))
            (sat-backend-cdcl/spec::forget
             ;; the model's clauses are a set: forget the last copy only
             (let ((key (sort (copy-list (spec-protocol:set-elements (first args))) #'<)))
               (when (zerop (decf (gethash key learnt-copies 0)))
                 (run action (first args)))))
            (t (apply #'run action args)))
          (record (spec-protocol:mangle-name action) args)))
      (values model (nreverse states)))))

(defun check-traced-run (clauses nvars &rest keys)
  "Run, replay on the model; T when every event was accepted and the answers agree."
  (multiple-value-bind (events sat watch-failures) (apply #'traced-run clauses nvars keys)
    (let ((model (replay-on-model clauses nvars events)))
      (and (zerop watch-failures)
           (eq (model-var model 'sat-backend-cdcl/spec::status) (if sat :sat :unsat))))))

;;; -------------------------------------------------------- frozen runs

(defun states->itf (states)
  "An ITF trace of recorded model STATES (action args . alist)."
  (make-instance
   'spec-protocol.itf:itf-trace
   :vars (mapcar #'car (cddr (first states)))
   :states (loop for (action args . alist) in states
                 for i from 0
                 collect (let ((values (make-hash-table :test #'equal)))
                           (loop for (name . value) in alist
                                 do (setf (gethash (spec-protocol:mangle-name name) values) value))
                           (setf (gethash "actionTaken" values) action
                                 (gethash "nondetPicks" values)
                                 (apply #'spec-protocol:rec
                                        (loop for a in args
                                              for k in (if (string= action "decide") '(:l) '(:c :l))
                                              append (list k (cons :some a)))))
                           (make-instance 'spec-protocol.itf:itf-state :index i :values values)))))

(defparameter *frozen-runs*
  ;; (name seed nvars nclauses parameters)
  `(("default-sat" 11 6 22 ())
    ("default-unsat" 3 5 26 ())
    ("restarts" 7 6 27 (:luby-unit 1))
    ("reductions" 34 8 36 (:luby-unit 1 :reduce-base 1 :reduce-increment 0))
    ("basic-min" 19 6 27 (:clause-minimization :basic :restart-policy :glucose :restart-window 2))
    ("stress" 23 7 31 ,*stress-parameters*))
  "Frozen traced runs: random 3-SAT instances near the threshold.")

(defun frozen-run-instance (seed nvars nclauses)
  (random-3sat (make-rng seed) nvars nclauses))

(defun freeze-cdcl-spec ()
  "Write the golden Quint text and the frozen runs."
  (with-open-file (out (model-golden-path) :direction :output :if-exists :supersede
                                           :external-format :utf-8)
    (write-string (spec-backend-quint:emit-to-string (cdcl-spec-module)) out))
  (ensure-directories-exist (model-traces-directory))
  (loop for (name seed nvars nclauses parameters) in *frozen-runs*
        do (let* ((clauses (frozen-run-instance seed nvars nclauses))
                  (events (traced-run clauses nvars :parameters parameters)))
             (spec-protocol.itf:write-itf
              (states->itf (nth-value 1 (replay-on-model clauses nvars events)))
              (merge-pathnames (format nil "cdcl-~a.itf.json" name) (model-traces-directory))))))

(defun trace-steps (trace)
  "(action . picks) of every step of an ITF TRACE after the first, ANALYSE left out."
  (loop for s in (rest (spec-protocol.itf:trace-states trace))
        for action = (spec-protocol.itf:state-action-taken s)
        unless (string= action "analyse")
          collect (cons action (spec-protocol.itf:state-nondet-picks s))))

(defun steps-equal (a b)
  (and (= (length a) (length b))
       (every (lambda (x y) (and (string= (car x) (car y)) (spec-protocol:spec-equal (cdr x) (cdr y))))
              a b)))

(defun rerun-frozen (trace clauses nvars parameters)
  "Re-run the solver on CLAUSES (TRACE's formula, in the order it was given)
with TRACE's decisions forced; the steps as TRACE-STEPS gives them."
  (let* ((decisions (loop for (action . picks) in (trace-steps trace)
                          when (string= action "decide") collect (cdr (assoc :l picks))))
         (pending decisions)
         (events (traced-run clauses nvars
                             :parameters parameters
                             :order (lambda (candidates)
                                      (declare (ignore candidates))
                                      (abs (first pending)))
                             :phase (lambda (v)
                                      (declare (ignore v))
                                      (plusp (pop pending))))))
    (multiple-value-bind (model states) (replay-on-model clauses nvars events)
      (declare (ignore model))
      (trace-steps (states->itf states)))))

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
                       always (check-traced-run clauses nvars :parameters parameters))
                 (format nil "~a: random 3-SAT" label))
             (multiple-value-bind (clauses n) (pigeonhole 4 3)
               (ok (check-traced-run clauses n :parameters parameters)
                   (format nil "~a: pigeonhole 4/3" label))))))

(deftest model-traced-edge-cases
  (ok (check-traced-run '(()) 1) "the empty clause")
  (ok (check-traced-run '((1) (-1)) 1) "contradicting units")
  (ok (check-traced-run '((1) (-1 2) (-2 3)) 3) "units only, level 0")
  (ok (check-traced-run '((1 -1) (2 3)) 3) "a tautology")
  (ok (check-traced-run '() 2) "no clause"))

(deftest model-broken-solver-is-caught
  ;; A hook that reports a decision of an assigned literal: the model refuses it.
  (let ((clauses '((1 2) (-1 3) (-2 -3))))
    (multiple-value-bind (events) (traced-run clauses 3)
      (let ((bad (append events (list '(:decide 1 9)))))
        (ok (signals (replay-on-model clauses 3 bad) 'spec-protocol:spec-action-disabled))))
    (multiple-value-bind (events) (traced-run '((1 2 3) (1 2 -3) (1 -2) (-1 3) (-1 -3)) 3)
      (let ((bad (mapcar (lambda (e) (if (eq (first e) :learn) (list :learn '(1 2 3) 3) e)) events)))
        (ok (signals (replay-on-model '((1 2 3) (1 2 -3) (1 -2) (-1 3) (-1 -3)) 3 bad)
                     'spec-protocol:spec-error)
            "a learnt clause that is not the 1UIP clause or a subset of it")))))

(deftest model-frozen-runs
  (let ((files (model-trace-files)))
    (ok (= (length *frozen-runs*) (length files)) "one file per frozen run")
    (loop for (name seed nvars nclauses parameters) in *frozen-runs*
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
             (ok (steps-equal (trace-steps trace) (rerun-frozen trace clauses nvars parameters))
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
