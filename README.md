# Erdős Problem #1167 is independent of ZFC (if supercompact cardinals are consistent)

Problem #1167 (Erdős–Hajnal–Rado) asks the following. Let `2 ≤ r < ω`, let `λ` be an infinite
cardinal, `γ ≥ 2`, and let `κ_α > r` (`α < γ`) be cardinals. Does

> `2^λ → (κ_α+1)^{r+1}_{α<γ}` imply `λ → (κ_α)^r_{α<γ}`?

(Cardinal addition, so `κ+1 = κ` for infinite `κ`.) This is `erdos_1167` in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1167.lean)
and [erdosproblems.com/1167](https://www.erdosproblems.com/1167).

## The answer

* **The implication can fail.** If `λ` is a supercompact cardinal, there is a forcing extension in
  which `λ` is a singular strong limit cardinal with `λ ↛ (λ,(3)_ω)²` and `2^λ → (λ+1,(4)_ω)³`. So the
  implication fails there for `r = 2`, with one target `λ` and `ω` targets equal to 3.
  Proof: [`counterexample.md`](counterexample.md).
* **The implication can hold.** Under GCH and a square principle, in particular if `V = L`, it holds
  for all parameters. Proof: [`positive.md`](positive.md).

So ZFC does not refute the statement; and if "ZFC + there is a supercompact cardinal" is consistent,
ZFC does not prove it.

The first part is new, as far as we know. It also gives a (consistent) negative answer to a question
of Erdős, Hajnal, Máté and Rado (1984, p. 144). In the second part only the bookkeeping is ours: it
rests on results of Erdős, Hajnal and Rado (1965), on the book of 1984, and on a theorem from DotCSV's
manuscript about problem #1218 (20 December 2026).

Problem #1218 is a question under GCH. GCH fails in our model, so #1218 is not decided here.

## Files

* [`proof.md`](proof.md): the statement and the list of all steps, each with its status (proved or
  cited) and the place of the proof. **Start here.**
* [`counterexample.md`](counterexample.md), [`positive.md`](positive.md): the two proofs, complete.
* [`zfc-results.md`](zfc-results.md): what can be proved about #1167 in ZFC alone. It contains a new
  stepping-up lemma for linear orders, and positive answers to Problems 40.4 and 40.6(ii) of the
  1984 book. The main result does not use it.
* [`notes/`](notes/): the reports of the independent AI referees, verbatim.
* [`checks/`](checks/): small programs that test finite versions of the combinatorial steps.
* [`RESEARCH.md`](RESEARCH.md): the research log: status checks, novelty search, routes that failed,
  reviews.
* [`COMPROBACIONES.md`](COMPROBACIONES.md): checks that need no mathematics (in Spanish).

## How to run the checks

Python 3 is enough, except for the two SAT checks, which need `pip install python-sat`.

```
python3 checks/review4/check_inference.py     # the deductions of counterexample.md, 6.1 and 6.4
python3 checks/review5/1_sat_lema33.py        # combinatorics of Lemma 3.3 (needs python-sat)
python3 checks/review5/2_transfer.py          # Transfer, Lemma 4.4(b)
python3 checks/review5/3_niveles.py           # the levels of section 6
python3 checks/review5/4_demasiado.py         # does the method prove too much? (it does not)
python3 checks/review6/gch_check.py           # positive.md, Theorem 2.1, against the 1984 book
python3 checks/review6/book_nsu.py            # the implication against the 1984 book, r = 2,…,5
python3 checks/review6/walk_check.py          # positive.md, property (6) of walks
python3 checks/review6/finite_check.py        # positive.md, 1.1 and 3.3, on finite sets
python3 checks/review7/closure.py             # counterexample.md, 6.1–6.4, from the clauses of 5.4 only
python3 checks/review7/lemma1_sat.py 2 3      # Lemma 3.3 again, for arities 2 and 3 (needs python-sat)
python3 checks/theorem_a_finite.py            # zfc-results.md, Theorem A
```

These are tests of finite analogues. They do not prove anything about infinite cardinals and do not
replace reading the proof. There is no Lean formalization: the first part needs forcing with a
supercompact cardinal, which is far from what Mathlib offers today.

## How this was made

At the request of Juan Rusakiewicz (@jrusakie), working in Claude Code:

* Claude Opus 5.6 (Anthropic) found the counterexample, put together the positive side and wrote
  `counterexample.md`, `positive.md` and `proof.md`.
* Claude Opus 5.5 (Anthropic) found and proved the results of `zfc-results.md` and did the first part
  of the literature search.
* The key theorem of `positive.md` §3 comes from DotCSV's manuscript, whose mathematics is credited
  there to OpenAI Codex. Our file has a shorter proof under a stronger hypothesis.
* Other instances of the same Claude models acted as adversarial referees (`notes/`). They found no
  major gap in the final proofs; every problem they reported was fixed.

No other model family and no human expert has reviewed the work.

## References

- [EHR65] P. Erdős, A. Hajnal, R. Rado, *Partition relations for cardinal numbers*, Acta Math. Acad.
  Sci. Hungar. 16 (1965) 93–196. [Scan](https://users.renyi.hu/~p_erdos/1965-14.pdf).
- [ErHa71] P. Erdős, A. Hajnal, *Unsolved problems in set theory*, Proc. Sympos. Pure Math. XIII
  Part I (1971) 17–48. [Scan](https://users.renyi.hu/~p_erdos/1971-28.pdf).
- [ErHa74] P. Erdős, A. Hajnal, *Unsolved and solved problems in set theory*, Proc. Sympos. Pure
  Math. XXV (1974) 269–287. [Scan](https://users.renyi.hu/~p_erdos/1974-36.pdf).
- [Ko25] P. Komjáth, *The Erdős–Hajnal problem list*, Bull. Symb. Logic 31 (2025) 418–461.
  [Author's copy](https://kope.web.elte.hu/html/p78.pdf). #1167 is Problem 2.
- [EHMR84] P. Erdős, A. Hajnal, A. Máté, R. Rado, *Combinatorial set theory: partition relations for
  cardinals*, North-Holland / Akadémiai Kiadó, 1984.
  [Scan at the MTA library](https://real-eod.mtak.hu/15973/) (PDF page = book page + 2).
- [D] DotCSV, *Walks and a partition problem at singular cardinals*, manuscript, 20 December 2026.
  [Folder on GitHub](https://github.com/dotcsv/ErdosProblems/tree/main/problems/1218).
