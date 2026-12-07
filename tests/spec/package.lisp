;;;; sat-backend-cdcl/spec: the CDCL search of src/search.lisp as an abstract
;;;; transition system, one DEFSPEC (spec-protocol): a CLOS class and a Quint
;;;; module (golden text: tests/spec/cdcl.qnt). sat-backend-cdcl/tests checks
;;;; the solver's traced runs (CDCL-BACKEND :TRACE-HOOK) against it, step by
;;;; step, and replays the frozen runs in tests/fixtures/traces/.

(defpackage #:sat-backend-cdcl/spec
  (:use #:cl #:spec-protocol)
  (:shadow #:step #:restart)
  (:export #:cdcl-spec))
