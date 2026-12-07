;;;; sat-backend-cdcl/model (0.5.0, sat-backend-cdcl#9): check a :TRACE-HOOK
;;;; run against the CDCL model (sat-backend-cdcl/spec), and replay the frozen
;;;; runs (tests/fixtures/traces/cdcl-*.itf.json). Was internal to
;;;; sat-backend-cdcl/tests.
;;;;
;;;; (traced-run clauses nvars &key parameters order phase hook)
;;;;     -> (values events sat): solve CLAUSES (lists of integer literals over
;;;;     1..NVARS) on a CDCL-BACKEND with PARAMETERS (initargs) and a trace
;;;;     hook; EVENTS in order, each (event . args). HOOK, when given, is called
;;;;     with each event first.
;;;; (check-traced-run clauses nvars events) -> the model after EVENTS.
;;;;     Signals at the first refused event: SPEC-ACTION-DISABLED (an event the
;;;;     model does not allow), SPEC-INVARIANT-VIOLATION, or SPEC-ERROR (a learnt
;;;;     clause the model cannot reach). Above *MAX-MODEL-VARIABLES* variables:
;;;;     CDCL-MODEL-TOO-LARGE first (CONTINUE: go on).
;;;; (replay-on-model clauses nvars events) -> (values model states): the same
;;;;     replay, STATES the model after start and after each action as
;;;;     (action args . alist).
;;;; (model-answer model) -> :SEARCHING, :SAT or :UNSAT.
;;;; (model-consts clauses nvars) -> the :CONSTS alist of MAKE-CLOS-DRIVER for
;;;;     a formula; (trace-consts trace nvars) the same from a frozen trace.
;;;; *FROZEN-RUNS*: (name seed nvars nclauses parameters) per frozen run; its
;;;;     formula is sat-protocol/conformance's
;;;;     (random-3sat (make-rng seed) nvars nclauses).
;;;; (frozen-run-file name), (frozen-run-files), (read-frozen-run name).
;;;; (replay-frozen-run name) -> :OK when the model's CLOS class follows the
;;;;     frozen run (a divergence signals, as REPLAY-TRACE).
;;;; (rerun-frozen trace clauses nvars parameters) -> the solver's steps with
;;;;     TRACE's decisions forced; compare with (trace-steps trace) by
;;;;     STEPS-EQUAL.
;;;;
;;;; Size: the model's invariants are brute force over assignments of the
;;;; variables, so a step costs about 2^nvars. PHP(5,4) (20 variables) used up
;;;; a 1 GB heap; *MAX-MODEL-VARIABLES* is 16.

(defpackage #:sat-backend-cdcl/model
  (:use #:cl)
  (:import-from #:sat-backend-cdcl/spec #:cdcl-spec)
  (:export #:traced-run
           #:check-traced-run
           #:replay-on-model
           #:events->steps
           #:model-instance
           #:model-answer
           #:model-consts
           #:trace-consts
           #:*max-model-variables*
           #:cdcl-model-too-large
           #:cdcl-model-too-large-variables
           #:cdcl-model-too-large-limit
           #:*frozen-runs*
           #:frozen-run-file
           #:frozen-run-files
           #:read-frozen-run
           #:replay-frozen-run
           #:trace-steps
           #:steps-equal
           #:rerun-frozen
           #:states->itf))

(in-package #:sat-backend-cdcl/model)

(defvar *max-model-variables* 16
  "Above this many variables CHECK-TRACED-RUN signals CDCL-MODEL-TOO-LARGE.")

(define-condition cdcl-model-too-large (spec-protocol:spec-error)
  ((variables :initarg :variables :reader cdcl-model-too-large-variables)
   (limit :initarg :limit :reader cdcl-model-too-large-limit))
  (:report (lambda (c s)
             (format s "~D variables: the CDCL model checks by brute force, above ~D a replay ~
                        may not finish or may exhaust the heap"
                     (cdcl-model-too-large-variables c) (cdcl-model-too-large-limit c)))))

(defun %check-size (nvars)
  (when (> nvars *max-model-variables*)
    (restart-case (error 'cdcl-model-too-large :variables nvars :limit *max-model-variables*
                                               :message "CDCL model too large")
      (continue ()
        :report "Replay anyway."
        nil))))

;;; ------------------------------------------------------------ values

(defun %ints->set (literals) (apply #'spec-protocol:make-set literals))

(defun %clauses->set (clauses)
  (apply #'spec-protocol:make-set (mapcar #'%ints->set clauses)))

(defun %clauses->cnf (clauses nvars)
  (let ((cnf (sat-protocol:make-cnf)))
    (loop for v from 1 to nvars do (sat-protocol:cnf-ensure-variable cnf v))
    (dolist (c clauses cnf)
      (sat-protocol:cnf-add-clause cnf c))))

;;; ------------------------------------------------------- traced runs

(defun traced-run (clauses nvars &key parameters order phase hook)
  "Solve CLAUSES (over 1..NVARS) on a CDCL-BACKEND with PARAMETERS and a trace
hook. Returns (values events sat): EVENTS in order, each (event . args). HOOK
is called with each event first."
  (let* ((events '())
         (backend (apply #'make-instance 'sat-backend-cdcl:cdcl-backend
                         :trace-hook (lambda (event &rest args)
                                       (when hook (apply hook event args))
                                       (push (cons event args) events))
                         parameters))
         (sat (nth-value 1 (sat-protocol:backend-solve backend (%clauses->cnf clauses nvars)
                                                       :order order :phase phase))))
    (values (nreverse events) sat)))

;;; ------------------------------------------------------ events -> model

(defun model-instance (clauses nvars)
  "A fresh instance of the model's class for CLAUSES over 1..NVARS."
  (make-instance (spec-protocol::%class-name (spec-protocol:find-spec 'cdcl-spec))
                 :vars (%ints->set (loop for v from 1 to nvars collect v))
                 :formulas (spec-protocol:make-set (%clauses->set clauses))
                 :max-learned most-positive-fixnum))

(defun model-consts (clauses nvars)
  "The :CONSTS of MAKE-CLOS-DRIVER for CLAUSES over 1..NVARS."
  `((sat-backend-cdcl/spec::vars . ,(%ints->set (loop for v from 1 to nvars collect v)))
    (sat-backend-cdcl/spec::formulas . ,(spec-protocol:make-set (%clauses->set clauses)))
    (sat-backend-cdcl/spec::max-learned . ,most-positive-fixnum)))

(defun trace-consts (trace nvars)
  "The :CONSTS of MAKE-CLOS-DRIVER for a frozen run TRACE over 1..NVARS."
  (let ((s (first (spec-protocol.itf:trace-states trace))))
    `((sat-backend-cdcl/spec::vars . ,(%ints->set (loop for v from 1 to nvars collect v)))
      (sat-backend-cdcl/spec::formulas
       . ,(spec-protocol:make-set (spec-protocol.itf:state-value s "clauses")))
      (sat-backend-cdcl/spec::max-learned . ,most-positive-fixnum))))

(defun model-answer (model)
  (spec-protocol:spec-state-get model 'sat-backend-cdcl/spec::status))

(defun %apply-model (model action &rest args)
  (let ((spec-protocol:*check-invariants* t))
    (apply #'spec-protocol:apply-action model action args)))

(defun events->steps (events)
  "The model actions of EVENTS: a list of (action . args), args as the model
takes them. ANALYSE steps are not listed (the model derives them)."
  (loop for (event . args) in events
        append (ecase event
                 (:propagate (destructuring-bind (l reason level) args
                               (declare (ignore level))
                               `((sat-backend-cdcl/spec::propagate ,(%ints->set reason) ,l))))
                 (:decide `((sat-backend-cdcl/spec::decide ,(first args))))
                 (:conflict `((sat-backend-cdcl/spec::detect-conflict ,(%ints->set (first args)))))
                 (:learn `((sat-backend-cdcl/spec::learn ,(%ints->set (first args)))))
                 (:backjump `((sat-backend-cdcl/spec::backjump)))
                 (:restart `((sat-backend-cdcl/spec::restart)))
                 (:forget `((sat-backend-cdcl/spec::forget ,(%ints->set (first args)))))
                 (:answer (if (eq (first args) :sat) `((sat-backend-cdcl/spec::answer-sat)) '())))))

(defun replay-on-model (clauses nvars events)
  "Replay EVENTS on a fresh model of CLAUSES. Returns (values model states),
STATES the model after start and after each action as (action args . alist).
Signals on a disabled action or a broken invariant."
  (let* ((model (model-instance clauses nvars))
         (learnt-copies (make-hash-table :test #'equal))
         (states '()))
    (flet ((record (action args)
             (push (list* action args (spec-protocol:spec-state-alist model)) states))
           (run (action &rest args)
             (apply #'%apply-model model action args)))
      (run 'sat-backend-cdcl/spec::start (%clauses->set clauses))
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

(defun check-traced-run (clauses nvars events)
  "Replay EVENTS (from TRACED-RUN or a :TRACE-HOOK) on the model of CLAUSES
over 1..NVARS; the model, or a condition at the first refused event. Above
*MAX-MODEL-VARIABLES*: CDCL-MODEL-TOO-LARGE first (CONTINUE: go on)."
  (%check-size nvars)
  (values (replay-on-model clauses nvars events)))

;;; -------------------------------------------------------- frozen runs

(defparameter *frozen-runs*
  ;; (name seed nvars nclauses parameters)
  '(("default-sat" 11 6 22 ())
    ("default-unsat" 3 5 26 ())
    ("restarts" 7 6 27 (:luby-unit 1))
    ("reductions" 34 8 36 (:luby-unit 1 :reduce-base 1 :reduce-increment 0))
    ("basic-min" 19 6 27 (:clause-minimization :basic :restart-policy :glucose :restart-window 2))
    ("stress" 23 7 31 (:restart-policy :glucose :restart-window 4 :clause-minimization :basic
                       :phase-saving nil :default-phase t :reduce-base 8 :reduce-increment 2)))
  "Frozen traced runs: random 3-SAT instances near the threshold, each
(sat-protocol/conformance:random-3sat (make-rng seed) nvars nclauses).")

(defun %traces-directory ()
  (asdf:system-relative-pathname "sat-backend-cdcl" "tests/fixtures/traces/"))

(defun frozen-run-file (name)
  (merge-pathnames (format nil "cdcl-~a.itf.json" name) (%traces-directory)))

(defun frozen-run-files ()
  "The frozen run files, in name order."
  (sort (directory (merge-pathnames "cdcl-*.itf.json" (%traces-directory)))
        #'string< :key #'namestring))

(defun read-frozen-run (name)
  (spec-protocol.itf:read-itf (frozen-run-file name)))

(defun %frozen-run (name)
  (or (assoc name *frozen-runs* :test #'string=)
      (error 'spec-protocol:spec-error :message (format nil "no frozen run ~s" name))))

(defun replay-frozen-run (name)
  "Replay frozen run NAME on the model's CLOS class: :OK, or the status of
REPLAY-TRACE (a divergence signals)."
  (destructuring-bind (name seed nvars &rest more) (%frozen-run name)
    (declare (ignore seed more))
    (let ((trace (read-frozen-run name)))
      (nth-value 1 (spec-protocol.mbt:replay-trace
                    (spec-protocol.mbt:make-clos-driver 'cdcl-spec :consts (trace-consts trace nvars))
                    trace)))))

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
