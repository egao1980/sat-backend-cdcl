(in-package #:sat-backend-cdcl/spec)

;;; CDCL search as an abstract transition system (src/search.lisp's header).
;;;
;;; - The input is one CNF of FORMULAS over VARS (a literal is +v / -v, a
;;;   clause a set of literals). Every check is brute force over VARS.
;;; - The trail is a list of entries: the literal, its decision level, whether
;;;   it is a decision, and its reason clause (empty for a decision).
;;; - One conflict at a time. LEARN takes the 1UIP clause, minimised or not
;;;   (any subset of it that still holds the asserting literal and follows from
;;;   the input), BACKJUMP goes to the clause's second-highest level, and the
;;;   next step must PROPAGATE its asserting literal.
;;; - DECIDE and SAT only at a propagation fixpoint, as the code's decision
;;;   point. SAT when every input clause has a true literal: the code answers
;;;   with a partial trail (unassigned variables read as false).
;;; - Watches are left out: the replay checks the two-watched-literal
;;;   invariant on the solver's own watch lists at each decision point.

(defspec cdcl-spec
    (:module "Cdcl"
     :instance ("CdclTest"
                (vars (set 1 2 3))
                (formulas (set
                           ;; satisfiable, needs a decision and propagation
                           (set (set 1 2) (set -1 3) (set -2 -3))
                           ;; unsatisfiable: every clause over 1 2 with a sign pattern
                           (set (set 1 2) (set 1 -2) (set -1 2) (set -1 -2))
                           ;; unsatisfiable, conflicts above level 0 and learning
                           (set (set 1 2 3) (set 1 2 -3) (set 1 -2) (set -1 3) (set -1 -3))
                           ;; satisfiable with a unit clause at level 0
                           (set (set 3) (set -3 1 2) (set -1 -2))
                           ;; every clause of width 3 over 1 2 3: unsatisfiable, two levels deep
                           (set (set 1 2 3) (set 1 2 -3) (set 1 -2 3) (set 1 -2 -3)
                                (set -1 2 3) (set -1 2 -3) (set -1 -2 3) (set -1 -2 -3))
                           ;; satisfiable by one assignment only
                           (set (set 1 2) (set -1 2) (set 2 3) (set -2 -3) (set 1 3 -2))
                           ;; the empty clause
                           (set (set))))
                (max-learned 4))
     :doc "CDCL: decide, propagate, conflict, analyse (1UIP), learn, backjump, restart, forget.")
  (const vars (set int))
  (const formulas (set (set (set int))))
  (const max-learned int)

  (type status (or :searching :sat :unsat))
  (type conflict (or :no-conflict (conflicting (set int))))
  (type pending (or :nothing (learnt (set int)) (asserting (set int))))

  (var clauses (set (set int)))
  (var learned (set (set int)))
  (var trail (list (rec (lit int) (level int) (decision bool) (reason (set int)))))
  (var level int)
  (var conflict conflict)
  (var pending pending)
  (var status status)

  ;; ------------------------------------------------------------ brute force
  (pure-def subsets ((s (set int)))
    (:returns (set (set int)))
    (fold s (set (set)) (lambda (acc x) (union acc (map acc (lambda (a) (union a (set x))))))))
  (pure-def lit-true ((a (set int)) (l int))
    (:returns bool)
    (if (> l 0) (in l a) (not (in (- 0 l) a))))
  (pure-def satisfied ((a (set int)) (cs (set (set int))))
    (:returns bool)
    (forall cs (lambda (c) (exists c (lambda (l) (lit-true a l))))))
  (val literals (union vars (map vars (lambda (v) (- 0 v)))))
  (val assignments (subsets vars))
  (def implied ((c (set int)))
    (:returns bool)
    (forall assignments (lambda (a) (implies (satisfied a clauses) (exists c (lambda (l) (lit-true a l)))))))
  (val input-unsat (not (exists assignments (lambda (a) (satisfied a clauses)))))

  ;; --------------------------------------------------------------- the trail
  (val assigned (foldl trail (set) (lambda (acc e) (union acc (set (field e lit))))))
  (def is-true ((l int)) (:returns bool) (in l assigned))
  (def is-false ((l int)) (:returns bool) (in (- 0 l) assigned))
  (def is-free ((l int)) (:returns bool) (and (not (in l assigned)) (not (in (- 0 l) assigned))))
  (def level-of ((l int))
    (:returns int)
    ;; the level of L's variable on the trail (-1 when unassigned)
    (foldl trail -1 (lambda (acc e) (if (or (= (field e lit) l) (= (field e lit) (- 0 l)))
                                         (field e level) acc))))
  (val all-clauses (union clauses learned))
  (def unit-p ((c (set int)) (l int))
    (:returns bool)
    (and (in l c) (is-free l) (forall (exclude c (set l)) (lambda (x) (is-false x)))))
  (def falsified ((c (set int))) (:returns bool) (forall c (lambda (x) (is-false x))))
  (val fixpoint
    (forall all-clauses (lambda (c) (and (not (falsified c))
                                         (not (exists c (lambda (l) (unit-p c l))))))))
  (val all-input-true (forall clauses (lambda (c) (exists c (lambda (l) (is-true l))))))
  (def at-level ((c (set int)) (k int))
    (:returns (set int))
    (filter c (lambda (l) (= (level-of l) k))))
  (val reasons (foldl trail (set) (lambda (acc e) (if (field e decision) acc (union acc (set (field e reason)))))))

  ;; ---------------------------------------------------------------- actions
  (action start ((f (set (set int))))
    (:returns bool)
    (setf clauses f learned (set) trail (list) level 0
          conflict :no-conflict pending :nothing status :searching))

  (action decide ((l int))
    (:returns bool)
    (:guard (= status :searching) (= conflict :no-conflict) (= pending :nothing)
            (in l literals) (is-free l) fixpoint (not all-input-true))
    (setf level (+ level 1)
          trail (append trail (rec (lit l) (level (+ level 1)) (decision t) (reason (set))))))

  (action propagate ((c (set int)) (l int))
    (:returns bool)
    (:guard (= status :searching) (= conflict :no-conflict)
            (in c all-clauses) (unit-p c l)
            (match pending
              ((asserting k) (= k c))
              ((learnt k) nil)
              (_ t)))
    (setf trail (append trail (rec (lit l) (level level) (decision nil) (reason c)))
          pending :nothing))

  (action detect-conflict ((c (set int)))
    (:returns bool)
    (:guard (= status :searching) (= conflict :no-conflict) (= pending :nothing)
            (in c all-clauses) (falsified c))
    (setf conflict (conflicting c)
          status (if (= level 0) :unsat :searching)))

  ;; One resolution step of the 1UIP analysis: resolve the conflict clause
  ;; with the reason of its newest literal of the current level.
  (action analyse
    (:guard (= status :searching) (> level 0)
            (match conflict
              ((conflicting k) (> (size (at-level k level)) 1))
              (_ nil)))
    (match conflict
      ((conflicting k)
       (let ((e (foldl trail (rec (lit 0) (level -1) (decision t) (reason (set)))
                       (lambda (acc x) (if (and (= (field x level) level) (in (- 0 (field x lit)) k))
                                           x acc)))))
         (setf conflict (conflicting (union (exclude k (set (- 0 (field e lit))))
                                            (exclude (field e reason) (set (field e lit))))))))
      (_ (setf conflict conflict))))

  ;; Learn C: the 1UIP clause without its level-0 literals, minimised or not.
  (action learn ((c (set int)))
    (:returns bool)
    (:guard (= status :searching) (> level 0) (< (size learned) max-learned)
            (match conflict
              ((conflicting k)
               (and (= (size (at-level k level)) 1)
                    (subseteq (at-level k level) c)
                    (subseteq c (filter k (lambda (x) (> (level-of x) 0))))
                    (implied c)))
              (_ nil)))
    (setf learned (union learned (set c))
          conflict :no-conflict
          pending (learnt c)))

  (action backjump
    (:guard (= status :searching)
            (match pending ((learnt k) t) (_ nil)))
    (match pending
      ((learnt k)
       (let ((target (fold k 0 (lambda (acc x) (if (and (< (level-of x) level) (> (level-of x) acc))
                                                   (level-of x) acc)))))
         (setf trail (select trail (lambda (e) (<= (field e level) target)))
               level target
               pending (asserting k))))
      (_ (setf pending pending))))

  (action restart
    (:guard (= status :searching) (= conflict :no-conflict) (= pending :nothing))
    (setf trail (select trail (lambda (e) (= (field e level) 0)))
          level 0))

  (action forget ((c (set int)))
    (:returns bool)
    (:guard (= status :searching) (= pending :nothing) (in c learned) (not (in c reasons)))
    (setf learned (exclude learned (set c))))

  (action answer-sat
    (:guard (= status :searching) (= conflict :no-conflict) (= pending :nothing)
            fixpoint all-input-true)
    (setf status :sat))

  ;; ------------------------------------------------------------- invariants
  (invariant learned-follow-from-input
    (forall learned (lambda (c) (implied c))))
  (invariant trail-consistent
    (and (forall assigned (lambda (l) (not (in (- 0 l) assigned))))
         (= (size assigned) (length trail))
         (= level (foldl trail 0 (lambda (acc e) (if (field e decision) (+ acc 1) acc))))))
  (invariant reasons-were-unit
    (item (foldl trail (tuple t (set) 0)
                 (lambda (acc e)
                   (tuple (and (item acc 1)
                               (>= (field e level) (item acc 3))
                               (or (field e decision)
                                   (and (in (field e lit) (field e reason))
                                        (forall (exclude (field e reason) (set (field e lit)))
                                                (lambda (x) (in (- 0 x) (item acc 2)))))))
                          (union (item acc 2) (set (field e lit)))
                          (field e level))))
          1))
  (invariant learned-unit-after-backjump
    (match pending
      ((asserting k) (= (size (filter k (lambda (l) (is-free l)))) 1))
      (_ t)))
  (invariant sat-only-when-satisfied
    (implies (= status :sat) (satisfied assigned clauses)))
  (invariant unsat-only-at-level-0
    (implies (= status :unsat)
             (and (= level 0) input-unsat (/= conflict :no-conflict))))

  (:spec-only
   (action init (nondet (f (one-of formulas)) (start f)))
   (action step
     (any
      (nondet (l (one-of literals)) (decide l))
      (nondet (c (one-of all-clauses)) (nondet (l (one-of c)) (propagate c l)))
      (nondet (c (one-of all-clauses)) (detect-conflict c))
      (analyse)
      (nondet (c (one-of (match conflict
                           ((conflicting k) (subsets (filter k (lambda (x) (> (level-of x) 0)))))
                           (_ (set (set))))))
        (learn c))
      (backjump)
      (restart)
      (nondet (c (one-of (if (= (size learned) 0) (set (set)) learned))) (forget c))
      (answer-sat)))))
