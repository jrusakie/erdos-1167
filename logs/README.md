# Logs

Output of the checks on our machine (macOS, Apple silicon), made by `LOG_DIR=logs bash verify.sh --checkers`, except `random-test.log`, which was made as described in [`checker/`](../checker/). The first line of each file names the command or the check. The [runs on GitHub](https://github.com/jrusakie/erdos-1167/actions)
repeat the checks, except the random test, on fresh machines (Linux); their logs can be downloaded there.

| File | Check | Expected |
|---|---|---|
| `statement.log` | the text of the statement and of Formal Conjectures; altered copies | equal; the altered copies are reported |
| `sources.log` | search of the sources for `sorry`, `axiom`, `native_decide` and similar commands | nothing outside the listed exceptions in two programs that inspect the declarations |
| `build.log` | `lake build` | no errors |
| `check.log` | `Check.lean`: the theorems of the paper and their axioms | `[propext, Classical.choice, Quot.sound]` |
| `controls.log` | `CheckControls.lean`: intermediate theorems and controls | the same axioms, or fewer |
| `audit.log` | `AxiomAudit.lean`: axioms of every declaration | nothing was rejected |
| `dependencies.log` | `Dependencies.lean`: what the theorems depend on, form of the inductive types | nothing was rejected |
| `leanchecker.log` | replay of every module by the kernel of Lean | no errors |
| `lean4lean-original.log`, `lean4lean-strict.log` | [Lean4Lean](../checker/) | all declarations accepted, controls as expected |
| `nanoda.log` | [nanoda](../checker/) | the same |
| `random-test.log` | random test of the strict variant, see [`checker/`](../checker/) | `BAD 0` |
