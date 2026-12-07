module Cdcl {
  const vars: Set[int]
  const formulas: Set[Set[Set[int]]]
  const maxLearned: int
  type Status = Searching | Sat | Unsat
  type Conflict = NoConflict | Conflicting(Set[int])
  type Pending = Nothing | Learnt(Set[int]) | Asserting(Set[int])
  var clauses: Set[Set[int]]
  var learned: Set[Set[int]]
  var trail: List[{ lit: int, level: int, decision: bool, reason: Set[int] }]
  var level: int
  var conflict: Conflict
  var pending: Pending
  var status: Status
  pure def subsets(s: Set[int]): Set[Set[int]] = s.fold(Set(Set()), ((acc, x) => acc.union(acc.map((a => a.union(Set(x)))))))
  pure def litTrue(a: Set[int], l: int): bool = (if ((l > 0)) l.in(a) else not((0 - l).in(a)))
  pure def satisfied(a: Set[int], cs: Set[Set[int]]): bool = cs.forall((c => c.exists((l => litTrue(a, l)))))
  val literals = vars.union(vars.map((v => (0 - v))))
  val assignments = subsets(vars)
  def implied(c: Set[int]): bool = assignments.forall((a => satisfied(a, clauses).implies(c.exists((l => litTrue(a, l))))))
  val inputUnsat = not(assignments.exists((a => satisfied(a, clauses))))
  val assigned = trail.foldl(Set(), ((acc, e) => acc.union(Set(e.lit))))
  def isTrue(l: int): bool = l.in(assigned)
  def isFalse(l: int): bool = (0 - l).in(assigned)
  def isFree(l: int): bool = (not(l.in(assigned)) and not((0 - l).in(assigned)))
  def levelOf(l: int): int = trail.foldl(-1, ((acc, e) => (if (((e.lit == l) or (e.lit == (0 - l)))) e.level else acc)))
  val allClauses = clauses.union(learned)
  def unitP(c: Set[int], l: int): bool = (l.in(c) and isFree(l) and c.exclude(Set(l)).forall((x => isFalse(x))))
  def falsified(c: Set[int]): bool = c.forall((x => isFalse(x)))
  val fixpoint = allClauses.forall((c => (not(falsified(c)) and not(c.exists((l => unitP(c, l)))))))
  val allInputTrue = clauses.forall((c => c.exists((l => isTrue(l)))))
  def atLevel(c: Set[int], k: int): Set[int] = c.filter((l => (levelOf(l) == k)))
  val reasons = trail.foldl(Set(), ((acc, e) => (if (e.decision) acc else acc.union(Set(e.reason)))))
  action start(f: Set[Set[int]]): bool = all {
    clauses' = f,
    learned' = Set(),
    trail' = [],
    level' = 0,
    conflict' = NoConflict,
    pending' = Nothing,
    status' = Searching,
  }
  action decide(l: int): bool = all {
    (status == Searching),
    (conflict == NoConflict),
    (pending == Nothing),
    l.in(literals),
    isFree(l),
    fixpoint,
    not(allInputTrue),
    level' = (level + 1),
    trail' = trail.append({ lit: l, level: (level + 1), decision: true, reason: Set() }),
    clauses' = clauses,
    learned' = learned,
    conflict' = conflict,
    pending' = pending,
    status' = status,
  }
  action propagate(c: Set[int], l: int): bool = all {
    (status == Searching),
    (conflict == NoConflict),
    c.in(allClauses),
    unitP(c, l),
    match pending {
      | Asserting(k) => (k == c)
      | Learnt(k) => false
      | _ => true
    },
    trail' = trail.append({ lit: l, level: level, decision: false, reason: c }),
    pending' = Nothing,
    clauses' = clauses,
    learned' = learned,
    level' = level,
    conflict' = conflict,
    status' = status,
  }
  action detectConflict(c: Set[int]): bool = all {
    (status == Searching),
    (conflict == NoConflict),
    (pending == Nothing),
    c.in(allClauses),
    falsified(c),
    conflict' = Conflicting(c),
    status' = (if ((level == 0)) Unsat else Searching),
    clauses' = clauses,
    learned' = learned,
    trail' = trail,
    level' = level,
    pending' = pending,
  }
  action analyse = all {
    (status == Searching),
    (level > 0),
    match conflict {
      | Conflicting(k) => (atLevel(k, level).size() > 1)
      | _ => false
    },
    match conflict {
      | Conflicting(k) => {
        val e = trail.foldl({ lit: 0, level: -1, decision: true, reason: Set() }, ((acc, x) => (if (((x.level == level) and (0 - x.lit).in(k))) x else acc)))
        conflict' = Conflicting(k.exclude(Set((0 - e.lit))).union(e.reason.exclude(Set(e.lit))))
      }
      | _ => conflict' = conflict
    },
    clauses' = clauses,
    learned' = learned,
    trail' = trail,
    level' = level,
    pending' = pending,
    status' = status,
  }
  action learn(c: Set[int]): bool = all {
    (status == Searching),
    (level > 0),
    (learned.size() < maxLearned),
    match conflict {
      | Conflicting(k) => ((atLevel(k, level).size() == 1) and atLevel(k, level).subseteq(c) and c.subseteq(k.filter((x => (levelOf(x) > 0)))) and implied(c))
      | _ => false
    },
    learned' = learned.union(Set(c)),
    conflict' = NoConflict,
    pending' = Learnt(c),
    clauses' = clauses,
    trail' = trail,
    level' = level,
    status' = status,
  }
  action backjump = all {
    (status == Searching),
    match pending {
      | Learnt(k) => true
      | _ => false
    },
    match pending {
      | Learnt(k) => {
        val target = k.fold(0, ((acc, x) => (if (((levelOf(x) < level) and (levelOf(x) > acc))) levelOf(x) else acc)))
        all {
          trail' = trail.select((e => (e.level <= target))),
          level' = target,
          pending' = Asserting(k),
        }
      }
      | _ => all {
        pending' = pending,
        level' = level,
        trail' = trail,
      }
    },
    clauses' = clauses,
    learned' = learned,
    conflict' = conflict,
    status' = status,
  }
  action restart = all {
    (status == Searching),
    (conflict == NoConflict),
    (pending == Nothing),
    trail' = trail.select((e => (e.level == 0))),
    level' = 0,
    clauses' = clauses,
    learned' = learned,
    conflict' = conflict,
    pending' = pending,
    status' = status,
  }
  action forget(c: Set[int]): bool = all {
    (status == Searching),
    (pending == Nothing),
    c.in(learned),
    not(c.in(reasons)),
    learned' = learned.exclude(Set(c)),
    clauses' = clauses,
    trail' = trail,
    level' = level,
    conflict' = conflict,
    pending' = pending,
    status' = status,
  }
  action answerSat = all {
    (status == Searching),
    (conflict == NoConflict),
    (pending == Nothing),
    fixpoint,
    allInputTrue,
    status' = Sat,
    clauses' = clauses,
    learned' = learned,
    trail' = trail,
    level' = level,
    conflict' = conflict,
    pending' = pending,
  }
  val learnedFollowFromInput = learned.forall((c => implied(c)))
  val trailConsistent = (assigned.forall((l => not((0 - l).in(assigned)))) and (assigned.size() == trail.length()) and (level == trail.foldl(0, ((acc, e) => (if (e.decision) (acc + 1) else acc)))))
  val reasonsWereUnit = trail.foldl((true, Set(), 0), ((acc, e) => ((acc._1 and (e.level >= acc._3) and (e.decision or (e.lit.in(e.reason) and e.reason.exclude(Set(e.lit)).forall((x => (0 - x).in(acc._2)))))), acc._2.union(Set(e.lit)), e.level)))._1
  val learnedUnitAfterBackjump = match pending {
    | Asserting(k) => (k.filter((l => isFree(l))).size() == 1)
    | _ => true
  }
  val satOnlyWhenSatisfied = (status == Sat).implies(satisfied(assigned, clauses))
  val unsatOnlyAtLevel_0 = (status == Unsat).implies(((level == 0) and inputUnsat and (conflict != NoConflict)))
  action init = {
    nondet f = formulas.oneOf()
    start(f)
  }
  action step = any {
    {
      nondet l = literals.oneOf()
      decide(l)
    },
    {
      nondet c = allClauses.oneOf()
      nondet l = c.oneOf()
      propagate(c, l)
    },
    {
      nondet c = allClauses.oneOf()
      detectConflict(c)
    },
    analyse,
    {
      nondet c = match conflict {
        | Conflicting(k) => subsets(k.filter((x => (levelOf(x) > 0))))
        | _ => Set(Set())
      }.oneOf()
      learn(c)
    },
    backjump,
    restart,
    {
      nondet c = (if ((learned.size() == 0)) Set(Set()) else learned).oneOf()
      forget(c)
    },
    answerSat,
  }
}

module CdclTest {
  import Cdcl(vars = Set(1, 2, 3), formulas = Set(Set(Set(1, 2), Set(-1, 3), Set(-2, -3)), Set(Set(1, 2), Set(1, -2), Set(-1, 2), Set(-1, -2)), Set(Set(1, 2, 3), Set(1, 2, -3), Set(1, -2), Set(-1, 3), Set(-1, -3)), Set(Set(3), Set(-3, 1, 2), Set(-1, -2)), Set(Set(1, 2, 3), Set(1, 2, -3), Set(1, -2, 3), Set(1, -2, -3), Set(-1, 2, 3), Set(-1, 2, -3), Set(-1, -2, 3), Set(-1, -2, -3)), Set(Set(1, 2), Set(-1, 2), Set(2, 3), Set(-2, -3), Set(1, 3, -2)), Set(Set())), maxLearned = 4).*
}
