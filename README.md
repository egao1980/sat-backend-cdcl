# sat-backend-cdcl

A [sat-protocol](https://github.com/egao1980/sat-protocol) backend: conflict-driven clause learning in the MiniSat / Glucose style. It has:

- two watched literals;
- first-UIP learning with clause minimisation;
- EVSIDS with phase saving;
- Luby or Glucose restarts;
- LBD-based learnt-clause reduction;
- assumption-based final-conflict cores for `backend-final-conflict`;
- 0.2.0: native incremental sessions (sat-protocol 0.3), one persistent solver per session;
- 0.3.0: DRAT proofs (sat-protocol 0.4): learnt clauses, deletions and the final clause go to the proof sink;
- 0.4.0: a trace hook (`:trace-hook`) and a formal model of the search that the tests check traced runs against.
- 0.5.0: `sat-backend-cdcl/model`, a public way to check a traced run against the model and to replay the frozen runs.

Pure Lisp, no dependencies beyond sat-protocol (0.4.0 from version 0.3.0 on).

**Status:** 0.1.0 (slice L2b-3 of Track L); 0.2.0 (slice L2b-2: native incremental sessions); 0.3.0 (DRAT proofs); 0.4.0 (a Quint model of the search, replayed on traced runs; both [cl-stack#615](https://github.com/egao1980/cl-stack/issues/615)); **0.5.0** (public model checks: `sat-backend-cdcl/model`). Brief: [cl-stack/docs/capabilities/logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/logic.md#l2b-3--sat-backend-cdcl-010-planned-cl-stack370). Motivation: proving optimality on weighted sequence-labelling / chain selection problems, where chronological DPLL finds good models but cannot prove the optimum ([cl-stack#370](https://github.com/egao1980/cl-stack/issues/370)).

## Use

Loading `sat-backend-cdcl` makes a `cdcl-backend` the default `sat-protocol:*sat-backend*` when none is set. Every sat-protocol front end works on it: `solve`, `solve-all`, `minimize` with each strategy, and `unsat-core`. `:core-guided` and `unsat-core :minimal nil` get small final-conflict cores.

```lisp
(make-instance 'sat-backend-cdcl:cdcl-backend
               :restart-policy :glucose      ; :luby (default) | :glucose | nil
               :clause-minimization :recursive
               :reduce-base 2000 :reduce-increment 300
               :budget-unit :decisions       ; or :conflicts
               :learnt-hook (lambda (literals lbd) ...))
```

`cdcl-backend-statistics` returns a plist of the last call's counters: `:decisions`, `:propagations`, `:conflicts`, `:learnt-clauses`, `:backjumps`, `:restarts`, `:reductions` and `:deleted-clauses`. The search rules, parameters and counters are specified in [src/search.lisp](src/search.lisp) and [src/backend.lisp](src/backend.lisp).

## Sessions

`(make-sat-session :backend (make-instance 'cdcl-backend))` opens a stateful session: the clauses, the learnt clauses, level-0 facts, activities and saved phases persist from one call to the next, and only the assumptions, hooks, budget, restart run and statistics are per call. New clauses join at level 0 without reloading anything. `session-minimize` runs sat-protocol's strategies through the same solver, so what one bound learns serves the next. The rules are in [src/session.lisp](src/session.lisp).

## Proofs

`(backend-features (make-instance 'cdcl-backend))` is `(:proof)`, so every sat-protocol front end takes `:proof` on it:

```lisp
(let ((c (make-proof-collector)))
  (solve (read-dimacs #p"php-6-5.cnf") :backend (make-instance 'cdcl-backend) :proof c)
  (sat-protocol/conformance:check-proof-record (first (proof-records c))))   ; => T
```

Each call logs its learnt clauses (after minimisation), the clauses a reduction deletes, and its end: the empty clause when the clauses alone are refuted, else the clause of the negated final-conflict assumptions. Stateful sessions log through the same calls, so their cumulative records check too. Without a sink a call reads the sink once and tests it per learnt clause; the soft proof benchmark shows no measurable cost. The rules are in [src/search.lisp](src/search.lisp) (PROOFS).

## Model (0.4.0)

The search as a formal model, checked against the solver ([#6](https://github.com/egao1980/sat-backend-cdcl/issues/6), part of [cl-stack#615](https://github.com/egao1980/cl-stack/issues/615)).

- `sat-backend-cdcl/spec`: one `defspec` ([spec-protocol](https://github.com/egao1980/spec-protocol)) in `tests/spec/cdcl-spec.lisp`: a CLOS class and a Quint module (golden text `tests/spec/cdcl.qnt`).
- State: the input clauses, learnt clauses, the trail (literal, level, decision or reason clause), the conflict, and the learnt clause waiting for its backjump and assertion.
- Actions: `decide`, `propagate`, `detect-conflict`, `analyse` (one 1UIP resolution step), `learn` (the 1UIP clause without level-0 literals, or a minimised subset that still follows from the input), `backjump`, `restart`, `forget`, `answer-sat`.
- Invariants: every learnt clause follows from the input; the trail is consistent and its levels count its decisions; each propagated literal had a reason that was unit under the earlier trail; after a backjump the learnt clause is unit; SAT only when every input clause has a true literal (the solver answers with a partial trail, see search.lisp 4b); UNSAT only with a conflict at level 0 on an unsatisfiable input.
- `:trace-hook` (a function of `(event &rest args)`, NIL by default) gets the search's events: `(:decide lit level)`, `(:assume lit level)`, `(:propagate lit reason level)`, `(:conflict clause level)`, `(:learn clause lbd)`, `(:backjump level)`, `(:restart)`, `(:forget clause)`, `(:answer :sat|:unsat)`. Without a hook each event site costs one slot test.
- The tests replay traced runs on the model's class, event by event: each event must be an enabled action, and every invariant must hold after it. Random 3-SAT near the threshold and a pigeonhole run in all nine named configurations. At each decision the solver's own watch lists are checked too: every clause of two or more literals is watched on its literals 0 and 1, and a clause whose false watch has been propagated has a true literal.
- Six traced runs are frozen as ITF in `tests/fixtures/traces/` (every action occurs, restarts and a reduction included). Each replays on the model (`clos-driver`), and on the solver: the same formula with the run's decisions forced through `:order` / `:phase` must give the same steps. With `quint` on `PATH` the tests also simulate the model and replay the simulations on its class. `(sat-backend-cdcl/tests::freeze-cdcl-spec)` rewrites the golden text and the frozen runs.

### Checking your own runs (0.5.0)

`sat-backend-cdcl/model` ([#9](https://github.com/egao1980/sat-backend-cdcl/issues/9)) has the mapping from hook events to model actions:

```lisp
(asdf:load-system "sat-backend-cdcl/model")
(let ((events (sat-backend-cdcl/model:traced-run '((1 2) (-1 2) (-2)) 2)))
  (sat-backend-cdcl/model:model-answer
   (sat-backend-cdcl/model:check-traced-run '((1 2) (-1 2) (-2)) 2 events)))
;; => :UNSAT  (a refused event signals spec-action-disabled, spec-invariant-violation or spec-error)
```

- `traced-run` (`:parameters`, `:order`, `:phase`, `:hook`), `check-traced-run`, `replay-on-model`, `model-answer`, `model-consts` / `trace-consts` (the `:consts` of `make-clos-driver`).
- Frozen runs: `*frozen-runs*` (name seed nvars nclauses parameters; the formula is sat-protocol/conformance's `(random-3sat (make-rng seed) nvars nclauses)`), `frozen-run-files`, `read-frozen-run`, `replay-frozen-run`, `rerun-frozen` with `trace-steps` / `steps-equal`.
- Size: the model checks by brute force over assignments, about 2^n per step. Replaying PHP(5,4) (20 variables) used up a 1 GB heap. Above `*max-model-variables*` (16) `check-traced-run` signals `cdcl-model-too-large` (`continue` replays anyway).
- TLC, exhaustive (TLC 2.19 on `quint compile --target tlaplus` of `CdclTest`): 3 variables, the seven formulas of the instance (SAT and UNSAT, units, the empty clause, all eight width-3 clauses), at most 4 learnt clauses: 186,969 distinct states, depth 44, every invariant holds (7 s). A variant that backjumps to level 0 breaks `learned-unit-after-backjump` at once.

## Tests

`cl-repo test` runs sat-protocol's conformance suite twice, once with the default parameters and once with stress parameters. Then it runs the CDCL tests:

- the parameters;
- decision order, phase saving and the `:order` / `:phase` hooks;
- budgets in decisions and in conflicts, with resumption;
- learnt clauses checked against brute force;
- the restart, reduction and backjump invariants;
- exact and random final-conflict cores;
- statuses against sat-backend-dpll.

Then the session tests: no session operation calls the from-scratch GFs, learnt clauses survive between calls, per-call statistics and budgets, clauses added at level 0, calls cut short, determinism, and every configuration against sat-backend-dpll. A soft benchmark reports a 50-segment chain solved incrementally against fresh solving, without a time gate.

The proof tests check every proof with sat-protocol's checker: the conformance proof checks (all run, both configurations), pigeonhole and hidden-core refutations in five configurations, deletions, 300 random 3-SAT seeds near the threshold (each a checked model or a checked proof), final-conflict clauses, long stateful sessions, and that a sink changes no answer or statistic. When drat-trim is on `PATH` (or `$SAT_DRAT_TRIM`) a few proofs are also checked with it. A soft benchmark reports the gate instances with no sink, a null sink and a collector.

Four performance gates follow, with the calibration in [tests/performance-test.lisp](tests/performance-test.lisp) and [tests/fixtures/PROVENANCE.md](tests/fixtures/PROVENANCE.md). Two of them are random 3-SAT and pigeonhole. The other two are instances DPLL cannot finish: a hidden unsatisfiable core, and weighted chains solved to proven optimality with `minimize :strategy :core-guided`.

## License

MIT, see [LICENSE](LICENSE).
