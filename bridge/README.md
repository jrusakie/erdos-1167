# The statement, compared in Lean

`Bridge.lean` imports the file `ErdosProblems/1167.lean` of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/e67fd72ee1f47cc0f1056536be90f642ba124d55) itself, at commit `e67fd72`, and proves by `rfl`
that the proposition asserted by `erdos_1167` there is the proposition `Statement` of this repository.

```
bash bridge/run.sh      # Lean 4.36.0; downloads the compiled Mathlib and compiles a part of Formal Conjectures; about 12 GB
```

- `make_bridge.py` writes `Bridge.lean` and `Altered.lean` from [`lean/Erdos1167/Partition.lean`](../lean/Erdos1167/Partition.lean). `run.sh` tests that they are up to date.
- `Altered.lean` differs in one symbol: `<` in the hypothesis on `κ` is `≤`. It must fail, and `run.sh` tests that it fails at the last `rfl` and nowhere above the last theorem.
- `run.sh` prints the axioms. The two theorems of the bridge do not depend on `sorryAx`, although the proof of `erdos_1167` in Formal Conjectures is `sorry`: only its type is used.

This folder is a separate project, because Formal Conjectures uses Lean and Mathlib 4.36.0 and the proofs here use 4.34.1. The two definitions are copied as text into `Bridge.lean`, so what is compared is their meaning in 4.36.0.
The comparison of the text for both versions is in [`checks/`](../checks/). The [workflow "Statement"](../.github/workflows/statement.yml) runs both on GitHub.
