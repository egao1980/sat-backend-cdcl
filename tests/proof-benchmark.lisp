(in-package #:sat-backend-cdcl/tests)

;;; Soft benchmark (reported, not gated): the performance gates' instances
;;; solved with no proof sink, with a sink that drops every line (the cost of
;;; emitting), and with a PROOF-COLLECTOR (the cost of keeping the proof).
;;; Each time is the best of RUNS runs. The no-sink time is the one 0.3.0's
;;; proofs must not change (compare it with 0.2.0's on the same machine).

(defclass null-proof-sink (proof-sink) ()
  (:documentation "A sink that drops every line."))

(defmethod proof-add ((sink null-proof-sink) clause)
  (declare (ignore clause))
  nil)

(defmethod proof-delete ((sink null-proof-sink) clause)
  (declare (ignore clause))
  nil)

(defun proof-benchmark-workloads ()
  "(label . function of PROOF) per workload; each solves its instances with
:PROOF PROOF on fresh backends."
  (let ((3sat (gate-3sat-instances))
        (php (multiple-value-list (pigeonhole 9 8)))
        (hidden (gate-hidden-core-instances))
        (chains (mapcar (lambda (ci) (multiple-value-list (chain-instance-cnf ci)))
                        (gate-chain-instances))))
    (list (cons "random 3-SAT batch"
                (lambda (proof)
                  (dolist (clauses 3sat)
                    (solve (clauses->cnf clauses 150) :backend (cdcl) :proof proof))))
          (cons "PHP(9,8)"
                (lambda (proof)
                  (solve (clauses->cnf (first php) (second php)) :backend (cdcl) :proof proof)))
          (cons "hidden cores"
                (lambda (proof)
                  (loop for (clauses . n) in hidden
                        do (solve (clauses->cnf clauses n) :backend (cdcl) :proof proof))))
          (cons "chains, :core-guided"
                (lambda (proof)
                  (loop for (cnf objective) in chains
                        do (minimize cnf objective :backend (cdcl) :strategy :core-guided
                                                   :proof proof)))))))

(defun run-proof-benchmark (&key (runs 5) (stream *standard-output*))
  "Time every workload: no sink, a null sink, a collector (the last two only
when CDCL-BACKEND has the :PROOF feature). Returns a list of (label none null
collector), seconds or NIL."
  (let ((logging (member :proof (backend-features (cdcl)))))
    (loop for (label . run) in (proof-benchmark-workloads)
          collect (let ((none (best-time runs (lambda () (funcall run nil))))
                        (null (and logging
                                   (best-time runs (lambda ()
                                                     (funcall run (make-instance 'null-proof-sink))))))
                        (collector (and logging
                                        (best-time runs (lambda ()
                                                          (funcall run (make-proof-collector)))))))
                    (format stream "~&proof benchmark: ~22A none ~7,3F s~@[, null sink ~7,3F s~]~@[, collector ~7,3F s~]~%"
                            label none null collector)
                    (finish-output stream)
                    (list label none null collector)))))

(deftest proof-benchmark
  (dolist (row (run-proof-benchmark))
    (destructuring-bind (label none null collector) row
      (ok t (format nil "proof benchmark (soft), ~A: no sink ~,3F s~@[, null sink ~,3F s~]~@[, collector ~,3F s~]"
                    label none null collector)))))
