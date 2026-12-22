;;;; State of the CDCL search in search.lisp: literal codes, the %SOLVER
;;;; structure, the clause store and its watch lists, the decision heap, the
;;;; trail and its levels, loading a CNF, publishing the statistics, and the
;;;; session pieces (growth, incremental clauses, the per-call reset). A
;;;; %SOLVER lives either for one BACKEND-SOLVE or BACKEND-FINAL-CONFLICT call
;;;; (%SETUP, %LOAD; nothing in it survives the call), or for a session's whole
;;;; life (session.lisp: %SETUP for no variable and no clause, then grown by
;;;; %ENSURE-VARIABLES, given clauses by %ADD-INPUT-CLAUSE, and reset per call
;;;; by %BEGIN-CALL).
;;;;
;;;; Literal codes: +v is 2v and -v is 2v+1, so negation is (LOGXOR l 1) and
;;;; the variable is (ASH l -1). Variable 0 is never assigned, so code 0 is a
;;;; literal that is never true.
;;;;
;;;; Clause ids: every clause, input or learnt, takes the next id; ids are
;;;; never reused, so among learnt clauses a higher id is a younger clause.
;;;; Each clause is a fresh (SIMPLE-ARRAY FIXNUM (*)) of literal codes. Input
;;;; clauses have LBD 0, learnt ones LBD >= 1. INPUTS[k] is the k-th input
;;;; clause (ordinal k, 0..M-1, in input order), the same vector as its store
;;;; entry. In a one-shot call the input clauses are ids 0..M-1 (ordinal = id)
;;;; and learnt clauses take the ids after them; in a session, input clauses
;;;; added after a call take ids after that call's learnt clauses.
;;;;
;;;; Watches: WATCHES[l] lists the clauses that watch literal l, as pairs
;;;; (entry, blocker) in a fixnum vector with WFILL[l] used entries. It is
;;;; visited when l becomes false. ENTRY is the clause id, or (LOGNOT id) for a
;;;; binary clause, whose blocker is always its other literal; a longer clause
;;;; watches its literals 0 and 1, and its blocker is some other literal of it.

(in-package #:sat-backend-cdcl)

;;; ------------------------------------------------------------------ types

(deftype %fixvec () '(simple-array fixnum (*)))
(deftype %bytevec () '(simple-array (signed-byte 8) (*)))
(deftype %dblvec () '(simple-array double-float (*)))

(defmacro %empty (element-type)
  "A shared empty vector, for the typed initforms of %SOLVER."
  `(load-time-value (make-array 0 :element-type ',element-type) t))

(declaim (inline %fixvec %bytevec %dblvec %lit %int))

(defun %fixvec (size &optional (initial 0))
  (make-array size :element-type 'fixnum :initial-element initial))

(defun %bytevec (size)
  (make-array size :element-type '(signed-byte 8) :initial-element 0))

(defun %dblvec (size)
  (make-array size :element-type 'double-float :initial-element 0d0))

(defun %lit (literal)
  "The code of the integer LITERAL."
  (declare (fixnum literal))
  (if (plusp literal) (* 2 literal) (1+ (* -2 literal))))

(defun %int (code)
  "The integer literal of CODE."
  (declare (fixnum code))
  (if (evenp code) (ash code -1) (- (ash code -1))))

(defun %clamp (integer)
  "INTEGER, at most MOST-POSITIVE-FIXNUM (a bound no counter reaches)."
  (min integer most-positive-fixnum))

(defun %double (real low high)
  "REAL as a double-float within [LOW, HIGH] (both double-floats)."
  (cond ((<= real low) low)
        ((>= real high) high)
        (t (float real 1d0))))

;;; -------------------------------------------------------------- the state

(defstruct (%solver (:constructor %make-solver (backend))
                    (:conc-name s-) (:copier nil) (:predicate nil))
  (backend nil)
  (n 0 :type fixnum)                    ; variables 1..N
  (m 0 :type fixnum)                    ; input clauses: ordinals 0..M-1 (INPUTS)
  ;; per literal code (2N+2; in a session, arrays may be longer: capacity)
  (lval (%empty (signed-byte 8)) :type %bytevec)    ; 1 true, -1 false, 0 unassigned
  (watches #() :type simple-vector)                 ; %FIXVEC of (entry, blocker) pairs
  (wfill (%empty fixnum) :type %fixvec)             ; used length of WATCHES[l]
  (in-core (%empty (signed-byte 8)) :type %bytevec) ; final conflict: 1 for the literals of S
  (mark (%empty fixnum) :type %fixvec)              ; session adds: STAMP marks, repeated literals
  ;; per variable (N+1)
  (level (%empty fixnum) :type %fixvec)
  (reason (%empty fixnum) :type %fixvec)            ; clause id, or -1
  (saved (%empty (signed-byte 8)) :type %bytevec)   ; saved phase: 1, -1, 0 none
  (act (%empty double-float) :type %dblvec)         ; EVSIDS activity
  (heap-index (%empty fixnum) :type %fixvec)        ; position in HEAP, or -1
  ;; Sessions only: clauses per variable and the "no live clause" mark.
  (var-live (%empty fixnum) :type %fixvec)
  (lit-clauses nil :type (or null simple-vector))
  (in-input (%empty (signed-byte 8)) :type %bytevec) ; 1: occurs in an input clause
  (seen (%empty (signed-byte 8)) :type %bytevec)    ; analysis marks, 0 outside them
  (cand (%empty fixnum) :type %fixvec)              ; ORDER candidates: STAMP marks
  ;; the trail: assigned literals in order; QHEAD: the next one to propagate
  (trail (%empty fixnum) :type %fixvec)
  (trail-size 0 :type fixnum)
  (qhead 0 :type fixnum)
  (dl 0 :type fixnum)                               ; the decision level
  ;; per level (N + assumptions + 2): TRAIL-LIM[L] and SCAN-AT[L] are the trail
  ;; size and the SAT-check scan position when level L+1 was opened
  (trail-lim (%empty fixnum) :type %fixvec)
  (scan-at (%empty fixnum) :type %fixvec)
  (level-stamp (%empty fixnum) :type %fixvec)       ; LBD: STAMP marks
  ;; the decision heap: input variables, greatest activity first, ties to the
  ;; lower index; assigned variables leave it lazily (at the top)
  (heap (%empty fixnum) :type %fixvec)
  (heap-size 0 :type fixnum)
  ;; the clause store, by id
  (clauses #() :type simple-vector)
  (nclauses 0 :type fixnum)
  (clause-lbd (%empty fixnum) :type %fixvec)        ; LBD at learning; 0 for input clauses
  (clause-act (%empty double-float) :type %dblvec)  ; learnt-clause activity
  (clause-lock (%empty fixnum) :type %fixvec)       ; reduction: STAMP marks of reasons
  (clause-deleted (%empty (signed-byte 8)) :type %bytevec)
  (clause-sat0 (%empty (signed-byte 8)) :type %bytevec)
  (learnts (%empty fixnum) :type %fixvec)           ; the learnt database, oldest first
  (nlearnts 0 :type fixnum)
  (inputs #() :type simple-vector)                  ; ordinal k -> the k-th input clause
  (refuted nil)                                     ; the input clauses alone are UNSAT
  ;; the SAT check (4b): every input clause before SCAN (an ordinal) is true;
  ;; SAT-LIT[k] is a literal that was true in input clause k when last checked
  ;; (0: none yet)
  (sat-lit (%empty fixnum) :type %fixvec)
  (scan 0 :type fixnum)
  ;; analysis buffers (N+1)
  (out (%empty fixnum) :type %fixvec)               ; the learnt clause
  (stack (%empty fixnum) :type %fixvec)
  (toclear (%empty fixnum) :type %fixvec)
  (nclear 0 :type fixnum)
  (stamp 0 :type fixnum)                            ; fresh marks for CAND, LEVEL-STAMP, CLAUSE-LOCK
  ;; assumptions, as codes in the given order
  (assumps (%empty fixnum) :type %fixvec)
  (nassumps 0 :type fixnum)
  ;; activity bumps and decays
  (var-inc 1d0 :type double-float)
  (var-decay 0.95d0 :type double-float)
  (cla-inc 1d0 :type double-float)
  (cla-decay 0.999d0 :type double-float)
  ;; the call's arguments and the backend's parameters
  (order nil)
  (phase nil)
  (learnt-hook nil)
  (trace nil)                                       ; the backend's TRACE-HOOK (0.4.0), or NIL
  (reported 0 :type fixnum)                         ; trail entries already traced
  (proof nil)                                       ; this call's proof sink (*PROOF-SINK*), or NIL
  (budget nil :type (or null (integer 0 *)))
  (budget-unit :decisions :type symbol)
  (want-core nil)
  (phase-saving t)
  (default-phase nil)
  (minimization :recursive :type symbol)
  (restart-policy :luby :type symbol)
  ;; :LUBY: run RUN-K ends after RUN-LIMIT = LUBY-UNIT * luby(RUN-K) learnt clauses
  (luby-unit 100 :type fixnum)
  (run-k 1 :type fixnum)
  (run-learnt 0 :type fixnum)
  (run-limit 100 :type fixnum)
  ;; :GLUCOSE: the LBDs of this run's last WINDOW learnt clauses
  (window 50 :type fixnum)
  (margin 0.8d0 :type double-float)
  (ring (%empty fixnum) :type %fixvec)
  (ring-count 0 :type fixnum)
  (ring-pos 0 :type fixnum)
  (ring-sum 0 :type fixnum)
  (lbd-total 0 :type fixnum)                        ; every LBD of the call
  ;; reduction: the next one is due at NEXT-REDUCE learnt clauses, counted by
  ;; ALL-LEARNT over every call on this %SOLVER (LEARNT in a one-shot call)
  (reduce-p t)
  (reduce-base 2000 :type fixnum)
  (reduce-inc 300 :type fixnum)
  (reduce-k 0 :type fixnum)
  (next-reduce 2000 :type fixnum)
  (all-learnt 0 :type fixnum)
  ;; the statistics (backend.lisp)
  (decisions 0 :type fixnum)
  (propagations 0 :type fixnum)
  (conflicts 0 :type fixnum)
  (learnt 0 :type fixnum)
  (backjumps 0 :type fixnum)
  (restarts 0 :type fixnum)
  (reductions 0 :type fixnum)
  (deleted 0 :type fixnum))

(defun %publish (s)
  "Store a fresh plist of S's counters as its backend's statistics."
  (declare (type %solver s))
  (setf (cdcl-backend-statistics (s-backend s))
        (list :decisions (s-decisions s) :propagations (s-propagations s)
              :conflicts (s-conflicts s) :learnt-clauses (s-learnt s)
              :backjumps (s-backjumps s) :restarts (s-restarts s)
              :reductions (s-reductions s) :deleted-clauses (s-deleted s))))

(defun %setup (s n m assumptions order phase budget want-core)
  "Size S for N variables, M input clauses and ASSUMPTIONS, start the
reduction schedule, and take the backend's parameters and the call's
arguments (%BEGIN-CALL)."
  (declare (type %solver s) (type fixnum n m))
  (let* ((backend (s-backend s))
         (nlits (+ 2 (* 2 n)))
         (nvars (1+ n))
         (capacity (+ m 64))
         (empty (%fixvec 0))
         (base (cdcl-backend-reduce-base backend)))
    (setf (s-n s) n
          (s-m s) m
          (s-lval s) (%bytevec nlits)
          (s-watches s) (make-array nlits :initial-element empty)
          (s-wfill s) (%fixvec nlits)
          (s-in-core s) (%bytevec nlits)
          (s-level s) (%fixvec nvars)
          (s-reason s) (%fixvec nvars -1)
          (s-saved s) (%bytevec nvars)
          (s-act s) (%dblvec nvars)
          (s-heap-index s) (%fixvec nvars -1)
          (s-in-input s) (%bytevec nvars)
          (s-seen s) (%bytevec nvars)
          (s-cand s) (%fixvec nvars)
          (s-trail s) (%fixvec nvars)
          (s-heap s) (%fixvec nvars)
          (s-clauses s) (make-array capacity :initial-element empty)
          (s-clause-lbd s) (%fixvec capacity)
          (s-clause-act s) (%dblvec capacity)
          (s-clause-lock s) (%fixvec capacity)
          (s-clause-deleted s) (%bytevec capacity)
          (s-clause-sat0 s) (%bytevec capacity)
          (s-learnts s) (%fixvec 64)
          (s-inputs s) (make-array m :initial-element empty)
          (s-sat-lit s) (%fixvec m)
          (s-out s) (%fixvec nvars)
          (s-stack s) (%fixvec nvars)
          (s-toclear s) (%fixvec nvars)
          (s-reduce-p s) (and base t)
          (s-reduce-base s) (if base (%clamp base) 0)
          (s-reduce-inc s) (%clamp (cdcl-backend-reduce-increment backend))
          (s-next-reduce s) (if base (%clamp base) 0))
    (%begin-call s assumptions order phase budget want-core)))

(defun %begin-call (s assumptions order phase budget want-core)
  "The per-call fields of S (session.lisp header, Per call): the call's
arguments, the backend's parameters, restart run 1 (its Luby limit, an empty
Glucose ring, the LBD total of this call's clauses only), the statistics from
0, and per-level arrays for N + assumptions + 2 levels. In a session it runs
at level 0, after %ENSURE-VARIABLES; what persists (clauses, the level-0
trail, activities and bumps, phases, the reduction schedule) is left alone.
Returns S."
  (declare (type %solver s) (type list assumptions))
  (let* ((backend (s-backend s))
         (nassumps (length assumptions))
         (nlevels (+ (s-n s) nassumps 2))
         (window (%clamp (cdcl-backend-restart-window backend))))
    (when (< (length (s-trail-lim s)) nlevels)
      ;; Nothing in them is live at level 0: TRAIL-LIM[0] and SCAN-AT[0] are
      ;; written when level 1 opens, and fresh LEVEL-STAMP zeros are below
      ;; STAMP. From a fresh %SOLVER (length 0) this is exactly NLEVELS.
      (let ((size (max nlevels (* 2 (length (s-trail-lim s))))))
        (setf (s-trail-lim s) (%fixvec size)
              (s-scan-at s) (%fixvec size)
              (s-level-stamp s) (%fixvec size))))
    (setf (s-assumps s) (let ((codes (%fixvec nassumps)))
                          (loop for a in assumptions for i from 0
                                do (setf (aref codes i) (%lit a)))
                          codes)
          (s-nassumps s) nassumps
          (s-order s) order
          (s-phase s) phase
          (s-budget s) budget
          (s-want-core s) want-core
          (s-learnt-hook s) (cdcl-backend-learnt-hook backend)
          (s-trace s) (cdcl-backend-trace-hook backend)
          (s-reported s) 0
          ;; Read once per call (proof.lisp of sat-protocol); NIL: no logging.
          (s-proof s) *proof-sink*
          (s-budget-unit s) (cdcl-backend-budget-unit backend)
          (s-phase-saving s) (cdcl-backend-phase-saving backend)
          (s-default-phase s) (cdcl-backend-default-phase backend)
          (s-minimization s) (cdcl-backend-clause-minimization backend)
          (s-var-decay s) (%double (cdcl-backend-variable-decay backend) 1d-100 1d0)
          (s-cla-decay s) (%double (cdcl-backend-clause-decay backend) 1d-100 1d0)
          (s-restart-policy s) (cdcl-backend-restart-policy backend)
          (s-luby-unit s) (%clamp (cdcl-backend-luby-unit backend))
          ;; the restart run: run 1, luby(1) = 1
          (s-run-k s) 1
          (s-run-learnt s) 0
          (s-run-limit s) (s-luby-unit s)
          (s-window s) window
          (s-margin s) (%double (cdcl-backend-restart-margin backend) 0d0 1d300)
          (s-ring s) (%fixvec (min window 64))
          (s-ring-count s) 0
          (s-ring-pos s) 0
          (s-ring-sum s) 0
          (s-lbd-total s) 0
          ;; the statistics
          (s-decisions s) 0
          (s-propagations s) 0
          (s-conflicts s) 0
          (s-learnt s) 0
          (s-backjumps s) 0
          (s-restarts s) 0
          (s-reductions s) 0
          (s-deleted s) 0)
    s))

;;; ------------------------------------------------------- clauses, watches

(defun %grow-clause-store (s)
  (declare (type %solver s))
  (let* ((old (length (s-clauses s)))
         (new (* 2 (max old 32))))
    (flet ((grow (vector element-type)
             (let ((grown (make-array new :element-type element-type
                                          :initial-element (coerce 0 element-type))))
               (replace grown vector)
               grown)))
      (setf (s-clauses s) (let ((grown (make-array new :initial-element (%fixvec 0))))
                            (replace grown (s-clauses s))
                            grown)
            (s-clause-lbd s) (grow (s-clause-lbd s) 'fixnum)
            (s-clause-act s) (grow (s-clause-act s) 'double-float)
            (s-clause-lock s) (grow (s-clause-lock s) 'fixnum)
            (s-clause-deleted s) (grow (s-clause-deleted s) '(signed-byte 8))
            (s-clause-sat0 s) (grow (s-clause-sat0 s) '(signed-byte 8))))))

(defun %add-clause (s literals lbd)
  "Store LITERALS (a fresh %FIXVEC) under the next id, with LBD; return the id."
  (declare (type %solver s) (type %fixvec literals) (type fixnum lbd))
  (let ((id (s-nclauses s)))
    (when (= id (length (s-clauses s)))
      (%grow-clause-store s))
    (setf (svref (s-clauses s) id) literals
          (aref (s-clause-lbd s) id) lbd
          (aref (s-clause-act s) id) 0d0
          (s-nclauses s) (1+ id))
    (when (s-lit-clauses s)
      (let ((lval (s-lval s)) (level (s-level s)))
        (if (loop for i from 0 below (length literals)
                  for l = (aref literals i)
                  thereis (and (= 1 (aref lval l))
                               (zerop (aref level (ash l -1)))))
            (setf (aref (s-clause-sat0 s) id) 1)
            (let ((lit-clauses (s-lit-clauses s))
                  (live (s-var-live s)))
              (loop for i from 0 below (length literals)
                    for l = (aref literals i)
                    for v = (ash l -1)
                    do (incf (aref live v))
                       (push id (svref lit-clauses l)))))))
    id))

(defun %note-level0-true (s literal)
  "Session bookkeeping: LITERAL just became true at level 0. Mark every clause
that contains it and is not yet marked satisfied for good, and remove each of
its variables from the live count (a variable whose count reaches 0 occurs
only in clauses true for good and needs no decision)."
  (when (s-lit-clauses s)
    (let ((clauses (s-clauses s)) (sat0 (s-clause-sat0 s))
          (deleted (s-clause-deleted s)) (live (s-var-live s)))
      (dolist (id (svref (s-lit-clauses s) literal))
        (declare (type fixnum id))
        (when (and (zerop (aref deleted id)) (zerop (aref sat0 id)))
          (setf (aref sat0 id) 1)
          (let ((c (svref clauses id)))
            (declare (type %fixvec c))
            (loop for i from 0 below (length c)
                  for v = (ash (aref c i) -1)
                  do (decf (aref live v)))))))))

(defun %drop-clause-live (s id)
  "Session bookkeeping: clause ID is being deleted, so remove its variables
from the live count when it was still active."
  (when (and (s-lit-clauses s) (zerop (aref (s-clause-sat0 s) id)))
    (setf (aref (s-clause-sat0 s) id) 1)
    (let ((live (s-var-live s))
          (c (svref (s-clauses s) id)))
      (declare (type %fixvec c))
      (loop for i from 0 below (length c)
            for v = (ash (aref c i) -1)
            do (decf (aref live v))))))

(defun %watch (s literal entry blocker)
  "Append the watch (ENTRY, BLOCKER) to WATCHES[LITERAL], growing it when full."
  (declare (type %solver s) (type fixnum literal entry blocker)
           (optimize (speed 3) (safety 1))
           #+sbcl (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let* ((watches (s-watches s))
         (wfill (s-wfill s))
         (ws (svref watches literal))
         (fill (aref wfill literal)))
    (declare (type %fixvec ws wfill) (type fixnum fill))
    (when (> (+ fill 2) (length ws))
      (let ((grown (%fixvec (max 8 (* 2 (length ws))))))
        (replace grown ws :end2 fill)
        (setf (svref watches literal) grown
              ws grown)))
    (setf (aref ws fill) entry
          (aref ws (1+ fill)) blocker
          (aref wfill literal) (+ fill 2))
    nil))

(defun %attach (s id)
  "Watch literals 0 and 1 of clause ID (two or more literals, no tautology)."
  (declare (type %solver s) (type fixnum id))
  (let* ((c (svref (s-clauses s) id))
         (a (aref c 0))
         (b (aref c 1)))
    (declare (type %fixvec c))
    (if (= 2 (length c))
        (let ((entry (lognot id)))
          (%watch s a entry b)
          (%watch s b entry a))
        (progn
          (%watch s a id b)
          (%watch s b id a)))))

;;; ------------------------------------------------------------------- heap

(declaim (inline %better))
(defun %better (act u v)
  "Variable U goes before V: greater activity, ties to the lower index."
  (declare (type %dblvec act) (type fixnum u v))
  (let ((x (aref act u)) (y (aref act v)))
    (or (> x y) (and (= x y) (< u v)))))

(defun %heap-up (s i)
  (declare (type %solver s) (type fixnum i)
           (optimize (speed 3) (safety 1)))
  (let* ((heap (s-heap s)) (index (s-heap-index s)) (act (s-act s))
         (v (aref heap i)))
    (declare (type fixnum v))
    (loop while (plusp i)
          do (let* ((parent (ash (1- i) -1))
                    (u (aref heap parent)))
               (if (%better act v u)
                   (setf (aref heap i) u (aref index u) i i parent)
                   (return))))
    (setf (aref heap i) v (aref index v) i)))

(defun %heap-down (s i)
  (declare (type %solver s) (type fixnum i)
           (optimize (speed 3) (safety 1)))
  (let* ((heap (s-heap s)) (index (s-heap-index s)) (act (s-act s))
         (size (s-heap-size s))
         (v (aref heap i)))
    (declare (type fixnum size v))
    (loop
      (let ((child (1+ (* 2 i))))
        (declare (type fixnum child))
        (when (>= child size) (return))
        (let ((right (1+ child)))
          (when (and (< right size) (%better act (aref heap right) (aref heap child)))
            (setf child right)))
        (let ((u (aref heap child)))
          (if (%better act u v)
              (setf (aref heap i) u (aref index u) i i child)
              (return)))))
    (setf (aref heap i) v (aref index v) i)))

(defun %heap-insert (s v)
  (declare (type %solver s) (type fixnum v))
  (let ((i (s-heap-size s)))
    (setf (aref (s-heap s) i) v
          (aref (s-heap-index s) v) i
          (s-heap-size s) (1+ i))
    (%heap-up s i)))

(defun %heap-pop (s)
  "Remove and return the first variable of the heap (it is not empty)."
  (declare (type %solver s))
  (let* ((heap (s-heap s))
         (top (aref heap 0))
         (size (1- (s-heap-size s))))
    (setf (aref (s-heap-index s) top) -1
          (s-heap-size s) size)
    (when (plusp size)
      (let ((last (aref heap size)))
        (setf (aref heap 0) last
              (aref (s-heap-index s) last) 0)
        (%heap-down s 0)))
    top))

(defun %heap-rebuild (s)
  "Restore the heap order after activities changed together (a rescale)."
  (declare (type %solver s))
  (loop for i from (1- (floor (s-heap-size s) 2)) downto 0
        do (%heap-down s i)))

;;; ------------------------------------------------------------------ trail

(declaim (inline %assign))
(defun %assign (s literal reason)
  "Make LITERAL true at the current level with REASON (a clause id or -1)."
  (declare (type %solver s) (type fixnum literal reason))
  (let ((lval (s-lval s))
        (v (ash literal -1))
        (size (s-trail-size s)))
    (setf (aref lval literal) 1
          (aref lval (logxor literal 1)) -1
          (aref (s-level s) v) (s-dl s)
          (aref (s-reason s) v) reason
          (aref (s-trail s) size) literal
          (s-trail-size s) (1+ size))
    (when (and (zerop (s-dl s)) (s-lit-clauses s))
      (%note-level0-true s literal))
    nil))

(defun %new-level (s)
  "Open level DL+1, remembering where the trail and the SAT-check scan stand."
  (declare (type %solver s))
  (let ((dl (s-dl s)))
    (setf (aref (s-trail-lim s) dl) (s-trail-size s)
          (aref (s-scan-at s) dl) (s-scan s)
          (s-dl s) (1+ dl))))

(defun %cancel-until (s target)
  "Undo every assignment above level TARGET. Each undone variable's value
becomes its saved phase, its reason is cleared and an input variable returns
to the heap; the SAT-check scan goes back to where it stood at TARGET."
  (declare (type %solver s) (type fixnum target)
           (optimize (speed 3) (safety 1)))
  (when (> (s-dl s) target)
    (let ((lval (s-lval s)) (trail (s-trail s)) (saved (s-saved s))
          (reason (s-reason s)) (in-input (s-in-input s)) (index (s-heap-index s))
          (start (aref (s-trail-lim s) target)))
      (declare (type fixnum start))
      (loop for i of-type fixnum from (1- (s-trail-size s)) downto start
            do (let* ((l (aref trail i))
                      (v (ash l -1)))
                 (setf (aref saved v) (if (evenp l) 1 -1)
                       (aref lval l) 0
                       (aref lval (logxor l 1)) 0
                       (aref reason v) -1)
                 (when (and (= 1 (aref in-input v)) (minusp (aref index v)))
                   (%heap-insert s v))))
      (setf (s-trail-size s) start
            (s-reported s) (min (s-reported s) start)
            (s-qhead s) start
            (s-scan s) (aref (s-scan-at s) target)
            (s-dl s) target))))

(defun %trail-literals (s)
  "A fresh list of the trail's integer literals, in assignment order (the
literals of a SAT answer)."
  (declare (type %solver s))
  (let ((trail (s-trail s)))
    (loop for i from 0 below (s-trail-size s)
          collect (%int (aref trail i)))))

;;; ----------------------------------------------------------------- trace
;;; 0.4.0: search.lisp, TRACE. Every call site tests (S-TRACE S) first, so a
;;; backend without a TRACE-HOOK pays one slot test per event site.

(defvar *traced-solver* nil
  "The %SOLVER whose event the trace hook is handling (for white-box tests).")

(defun %trace (s event &rest args)
  (declare (type %solver s))
  (let ((*traced-solver* s))
    (apply (the function (s-trace s)) event args)))

(defun %clause-literals (s id)
  "A fresh list of clause ID's integer literals."
  (declare (type %solver s) (type fixnum id))
  (map 'list #'%int (the %fixvec (svref (s-clauses s) id))))

(defun %trace-trail (s)
  "Trace the trail entries not traced yet: (:PROPAGATE literal reason level)
for each implied one (decisions and assumptions are traced where they are made)."
  (declare (type %solver s))
  (let ((trail (s-trail s)) (reason (s-reason s)) (level (s-level s)))
    (loop for i from (s-reported s) below (s-trail-size s)
          do (let* ((l (aref trail i)) (v (ash l -1)) (r (aref reason v)))
               (when (>= r 0)
                 (%trace s :propagate (%int l) (%clause-literals s r) (aref level v)))))
    (setf (s-reported s) (s-trail-size s))))

;;; ------------------------------------------------------------------- load

(defun %load (s clause-lists)
  "R1: store CLAUSE-LISTS (CNF-CLAUSES of the call's CNF) as ids 0..M-1, each
without repeated literals (first occurrences kept); watch every clause of two
or more literals that is not a tautology; put the variables of the input
clauses in the heap; assign the unit clauses at level 0 in input order, each
with its clause as reason (one :PROPAGATIONS). Returns NIL after a conflict
(an empty clause, or a unit whose literal is already false: one :CONFLICTS),
else T."
  (declare (type %solver s) (type list clause-lists)
           (optimize (speed 1) (safety 1)))
  (let* ((n (s-n s))
         (m (s-m s))
         (nlits (+ 2 (* 2 n)))
         (clauses (s-clauses s))
         (inputs (s-inputs s))
         (mark (%fixvec nlits))
         (occurrences (%fixvec nlits))
         (tautology (%bytevec m))
         (buffer (%fixvec nlits))
         (in-input (s-in-input s))
         (lval (s-lval s)))
    (loop for clause in clause-lists
          for id of-type fixnum from 0
          do (let ((size 0) (stamp (1+ id)) (taut nil))
               (declare (type fixnum size stamp))
               (dolist (literal clause)
                 (let ((l (%lit literal)))
                   (unless (= stamp (aref mark l))
                     (when (= stamp (aref mark (logxor l 1)))
                       (setf taut t))
                     (setf (aref mark l) stamp
                           (aref buffer size) l)
                     (incf size))))
               (when (zerop size)
                 (when (s-trace s) (%trace s :conflict '() 0))
                 (incf (s-conflicts s))
                 (return-from %load nil))
               (let ((c (subseq buffer 0 size)))
                 (setf (svref clauses id) c
                       (svref inputs id) c)
                 (loop for l across c do (setf (aref in-input (ash l -1)) 1))
                 (cond (taut (setf (aref tautology id) 1))
                       ((>= size 2) (loop for l across c do (incf (aref occurrences l))))))))
    (setf (s-nclauses s) m)
    (let ((watches (s-watches s)))
      (loop for l from 2 below nlits
            for k = (aref occurrences l)
            when (plusp k) do (setf (svref watches l) (%fixvec (* 2 k)))))
    (loop for id from 0 below m
          when (and (zerop (aref tautology id)) (>= (length (svref clauses id)) 2))
            do (%attach s id))
    ;; Activities are all 0, so the variables in index order form a heap.
    (let ((heap (s-heap s)) (index (s-heap-index s)) (size 0))
      (declare (type fixnum size))
      (loop for v from 1 to n
            when (= 1 (aref in-input v))
              do (setf (aref heap size) v (aref index v) size)
                 (incf size))
      (setf (s-heap-size s) size))
    (loop for id from 0 below m
          for c of-type %fixvec = (svref clauses id)
          when (= 1 (length c))
            do (let ((l (aref c 0)))
                 (case (aref lval l)
                   (1)
                   (-1 (when (s-trace s)
                         (%trace-trail s)
                         (%trace s :conflict (list (%int l)) 0))
                    (incf (s-conflicts s))
                    (return-from %load nil))
                   (t (%assign s l id)
                    (incf (s-propagations s))))))
    t))

;;; ---------------------------------------------------------------- session
;;; session.lisp's pieces of a persistent %SOLVER. Every one runs at level 0,
;;; between two calls.

(defun %ensure-variables (s n)
  "Grow S to variables 1..N. Capacity doubles (growth is amortised O(1) per
variable); contents are kept, and new slots start as %SETUP starts them:
unassigned, reason -1, no phase, activity 0, out of the heap, not an input
variable. Returns S."
  (declare (type %solver s) (type fixnum n))
  (let ((capacity (1- (length (s-level s)))))
    (when (> n capacity)
      (let* ((new (max n (* 2 capacity) 16))
             (nlits (+ 2 (* 2 new)))
             (nvars (1+ new))
             ;; Never written: %WATCH allocates before its first write.
             (empty (%fixvec 0)))
        (flet ((grow-fix (old size &optional (initial 0))
                 (replace (%fixvec size initial) old))
               (grow-byte (old size)
                 (replace (%bytevec size) old))
               (grow-double (old size)
                 (replace (%dblvec size) old)))
          (setf (s-lval s) (grow-byte (s-lval s) nlits)
                (s-watches s) (replace (make-array nlits :initial-element empty) (s-watches s))
                (s-wfill s) (grow-fix (s-wfill s) nlits)
                (s-in-core s) (grow-byte (s-in-core s) nlits)
                (s-mark s) (grow-fix (s-mark s) nlits)
                (s-level s) (grow-fix (s-level s) nvars)
                (s-reason s) (grow-fix (s-reason s) nvars -1)
                (s-saved s) (grow-byte (s-saved s) nvars)
                (s-act s) (grow-double (s-act s) nvars)
                (s-heap-index s) (grow-fix (s-heap-index s) nvars -1)
                (s-var-live s) (grow-fix (s-var-live s) nvars)
                (s-lit-clauses s) (let ((grown (make-array nlits :initial-element nil)))
                                    (when (s-lit-clauses s)
                                      (replace grown (s-lit-clauses s)))
                                    grown)
                (s-in-input s) (grow-byte (s-in-input s) nvars)
                (s-seen s) (grow-byte (s-seen s) nvars)
                (s-cand s) (grow-fix (s-cand s) nvars)
                (s-trail s) (grow-fix (s-trail s) nvars)
                (s-heap s) (grow-fix (s-heap s) nvars)
                ;; analysis buffers: nothing in them is live between calls
                (s-out s) (%fixvec nvars)
                (s-stack s) (%fixvec nvars)
                (s-toclear s) (%fixvec nvars)))))
    (when (> n (s-n s))
      (setf (s-n s) n))
    s))

(defun %grow-inputs (s)
  "Double the input-ordinal index (INPUTS and SAT-LIT); ordinals >= M are
never read."
  (declare (type %solver s))
  (let ((new (* 2 (max 32 (length (s-inputs s))))))
    (setf (s-inputs s) (replace (make-array new :initial-element (%fixvec 0)) (s-inputs s))
          (s-sat-lit s) (replace (%fixvec new) (s-sat-lit s)))))

(defun %add-input-clause (s clause)
  "session.lisp's add rule for one CLAUSE (integer literals over 1..N), at
level 0. Stored after the earlier input clauses as R1 (%LOAD) stores one:
repeated literals dropped (first occurrences kept), a tautology stored and
never watched, every variable an input variable and in the heap. Then, against
the level-0 assignment: a literal true, satisfied for good (not watched); every
literal false (the empty clause included), REFUTED; exactly one literal not
false, assigned at level 0 with the clause as its reason (pending: QHEAD is
left, so it propagates at the next call); otherwise watched on two unassigned
literals. No search, no statistics, no hook."
  (declare (type %solver s) (type list clause))
  (let ((mark (s-mark s)) (lval (s-lval s)) (stamp (incf (s-stamp s)))
        (codes '()) (size 0) (tautology nil))
    (declare (type %fixvec mark) (type %bytevec lval) (type fixnum stamp size))
    (dolist (literal clause)
      (let ((l (%lit literal)))
        (unless (= stamp (aref mark l))
          (when (= stamp (aref mark (logxor l 1)))
            (setf tautology t))
          (setf (aref mark l) stamp)
          (push l codes)
          (incf size))))
    (when (zerop size)
      (setf (s-refuted s) t)
      (return-from %add-input-clause nil))
    (let* ((c (make-array size :element-type 'fixnum :initial-contents (nreverse codes)))
           (id (%add-clause s c 0))
           (k (s-m s)))
      (declare (type %fixvec c) (type fixnum id k))
      (when (= k (length (s-inputs s)))
        (%grow-inputs s))
      (setf (svref (s-inputs s) k) c
            (aref (s-sat-lit s) k) 0
            (s-m s) (1+ k))
      ;; Its variables are input variables; an unassigned one joins the heap
      ;; (one assigned at level 0 never needs a decision).
      (let ((in-input (s-in-input s)) (index (s-heap-index s)))
        (loop for l of-type fixnum across c
              for v of-type fixnum = (ash l -1)
              do (setf (aref in-input v) 1)
                 (when (and (minusp (aref index v)) (zerop (aref lval l)))
                   (%heap-insert s v))))
      ;; A tautology has a true literal or two unassigned ones: no outcome
      ;; below applies, and it is never watched.
      (unless tautology
        ;; The literals that are not false move to the front, in order.
        (let ((true 0) (free 0))
          (declare (type fixnum true free))
          (loop for i of-type fixnum from 0 below size
                for l of-type fixnum = (aref c i)
                do (case (aref lval l)
                     (1 (setf true l)
                      (return))
                     (0 (rotatef (aref c free) (aref c i))
                      (incf free))))
          (cond ((plusp true)
                 (setf (aref (s-sat-lit s) k) true))
                ((zerop free)
                 (setf (s-refuted s) t))
                ((= free 1)
                 (%assign s (aref c 0) id)
                 (setf (aref (s-sat-lit s) k) (aref c 0)))
                (t
                 (%attach s id))))))
    nil))

(defun %repair-heap (s)
  "Put every unassigned input variable that is out of the heap back into it,
in index order. Needed only after a call cut short between a heap pop and its
assignment (a throw out of PHASE at 4d); otherwise a no-op."
  (declare (type %solver s))
  (let ((lval (s-lval s)) (in-input (s-in-input s)) (index (s-heap-index s)))
    (loop for v from 1 to (s-n s)
          when (and (= 1 (aref in-input v)) (minusp (aref index v))
                    (zerop (aref lval (* 2 v))))
            do (%heap-insert s v))))
