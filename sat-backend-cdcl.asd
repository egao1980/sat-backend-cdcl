(defsystem "sat-backend-cdcl"
  :version "0.5.1"
  :description "sat-protocol backend: conflict-driven clause learning (watched literals, 1UIP learning, VSIDS, restarts, final-conflict cores, native incremental sessions, DRAT proofs)"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ((:version "sat-protocol" "0.4.0"))
  :serial t
  :pathname "src"
  :components ((:file "package")
               (:file "backend")
               (:file "solver")
               (:file "search")
               ;; 0.2.0 (L2b-2)
               (:file "session"))
  :in-order-to ((test-op (test-op "sat-backend-cdcl/tests"))))

;;; 0.4.0: the CDCL search as a formal model (a DEFSPEC; Quint text by
;;; spec-backend-quint), checked against traced runs in the tests.
(defsystem "sat-backend-cdcl/spec"
  :depends-on ("spec-protocol")
  :pathname "tests/spec"
  :serial t
  :components ((:file "package")
               (:file "cdcl-spec")))

;;; 0.5.0: check a :TRACE-HOOK run against the model, replay the frozen runs
;;; (public; was internal to the tests, sat-backend-cdcl#9).
(defsystem "sat-backend-cdcl/model"
  :depends-on ("sat-backend-cdcl" "sat-backend-cdcl/spec" "spec-protocol" "json-backend-jzon")
  :pathname "src"
  :components ((:file "model")))

;;; sat-protocol's conformance suite (twice: default and stress parameters;
;;; it includes the session checks), CDCL-specific tests, the performance
;;; gates and the session benchmark. sat-backend-dpll is the status oracle for
;;; mid-sized instances and the calibration baseline.
(defsystem "sat-backend-cdcl/tests"
  :depends-on ("sat-backend-cdcl" "sat-protocol/conformance" "sat-backend-dpll"
               ;; sat-protocol 0.6: the session model's trace replay in the conformance suite
               (:version "sat-protocol" "0.6.0")
               ;; the optional drat-trim cross-check runs it
               "process-backend-uiop"
               ;; 0.4.0: the model, its Quint text and the frozen runs
               "sat-backend-cdcl/spec" "sat-backend-cdcl/model" "spec-backend-quint" "json-backend-jzon"
               (:version "rove" "0.15.1")
               (:version "rove-fixtures" "0.1.2"))
  :pathname "tests"
  :serial t
  :components ((:file "package")
               (:file "instances")
               (:file "backend-test")
               (:file "learning-test")
               (:file "final-conflict-test")
               (:file "status-test")
               (:file "performance-test")
               ;; 0.2.0 (L2b-2)
               (:file "session-test")
               (:file "session-benchmark")
               ;; 0.3.0 (proofs)
               (:file "proof-test")
               (:file "proof-benchmark")
               ;; 0.4.0 (the CDCL model)
               (:file "model-test"))
  :perform (test-op (o c)
             (unless (symbol-call :sat-backend-cdcl/tests :run-with-cdcl)
               (error "tests failed for ~A" (component-name c)))))
