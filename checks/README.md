# Finite checks

These programs were written before the Lean project ([`../lean/`](../lean/)). They test finite analogues of combinatorial steps.
They prove nothing about infinite cardinals, and the main result does not depend on them. Python 3 is enough, except for the two SAT
checks, which need `pip install python-sat`. Run them from the root of the repository.

| Command | What it tests |
|---|---|
| `python3 checks/review4/check_inference.py` | the deductions of `counterexample.md`, 6.1 and 6.4 |
| `python3 checks/review5/1_sat_lema33.py` | the combinatorics of `counterexample.md`, Lemma 3.3 (python-sat) |
| `python3 checks/review5/2_transfer.py` | Transfer, `counterexample.md`, Lemma 4.4(b) |
| `python3 checks/review5/3_niveles.py` | the levels of `counterexample.md`, section 6 |
| `python3 checks/review5/4_demasiado.py` | does the method prove too much? (it does not) |
| `python3 checks/review6/gch_check.py` | `positive.md`, Theorem 2.1, against the 1984 book |
| `python3 checks/review6/book_nsu.py` | the implication of #1167 against the 1984 book, `r = 2,…,5` |
| `python3 checks/review6/walk_check.py` | `positive.md`, property (6) of walks |
| `python3 checks/review6/finite_check.py` | `positive.md`, 1.1 and 3.3, on finite sets |
| `python3 checks/review7/closure.py` | `counterexample.md`, 6.1–6.4, from the clauses of 5.4 only |
| `python3 checks/review7/lemma1_sat.py 2 3` | Lemma 3.3 again, for arities 2 and 3 (python-sat) |
| `python3 checks/zfc_results_theorem_a.py` | `zfc-results.md`, Theorem A. **Not** Theorem A of the main result |
