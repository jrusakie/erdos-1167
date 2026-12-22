# Erdős Problem #1167 is independent of ZFC (if supercompact cardinals are consistent)

Problem #1167 (Erdős, Hajnal and Rado) asks the following. Let `2 ≤ r < ω`, let `λ` be an infinite
cardinal, `γ ≥ 2`, and let `κ_α > r` (`α < γ`) be cardinals. Does

> `2^λ → (κ_α+1)^{r+1}_{α<γ}` imply `λ → (κ_α)^r_{α<γ}`?

(Cardinal addition, so `κ+1 = κ` for infinite `κ`.) This is `erdos_1167` in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1167.lean)
and [erdosproblems.com/1167](https://www.erdosproblems.com/1167).

## The answer

* **The implication can fail (Theorem A).** From a supercompact cardinal one gets a model of ZFC in
  which some `λ` is a singular limit cardinal with `λ ↛ (λ,(3)_ω)²` and `2^λ → (λ,(4)_ω)³`. So the
  implication fails there for `r = 2`, with one target `λ` and `ω` targets equal to 3.
* **The implication can hold (Theorem B).** Under GCH and Jensen's square principle at singular cardinals, in particular if `V = L`,
  it holds for all parameters.

So, if "ZFC + there is a supercompact cardinal" is consistent, ZFC neither proves nor refutes the statement.
(For "does not refute" the consistency of ZFC is enough; for this, use the ordinary proof in [`positive.md`](positive.md) instead of the Lean theorem, see `proof.md`, section 2.)

## How it is proved, and how to check it

**Start with [`proof.md`](proof.md).** It is short, because most of the proof is machine-checked:

* **Theorem B is one Lean theorem**, `statement_of_gch_of_square` (about 5,000 lines). Only the theorems of Gödel and Jensen about `L` are quoted.
* **Theorem A is a chain of Lean theorems**, about 7,000 lines: the Cohen part, Magidor's forcing with its pure decision property, the
  facts about supercompact cardinals, the positive relation, the negative relation, and the conclusion `¬ Statement`.
* **Not in Lean** are the choice of the first model (Laver's theorem and a reflection argument), the two passages from a model of set theory to a generic extension,
  the theorems of Gödel and Jensen, and the interpretation of Lean in ZFC. They are in sections 3, 4 and 5 of `proof.md` (about three pages). The passages are of the kind
  "a generic filter meets every dense set of the ground model"; their logic is checked in Lean too, in an abstract form (`Passages.lean`).

The Lean project is in [`lean/`](lean/) (Lean 4.34.1, Mathlib v4.34.1, no `sorry`, only the standard axioms
`propext`, `Classical.choice`, `Quot.sound`):

```
cd lean
lake exe cache get           # downloads the compiled Mathlib
lake build                   # a few minutes
lake env lean Check.lean     # restates the main theorems and prints their axioms
```

[`lean/README.md`](lean/README.md) lists what a referee has to read.

## Other files

* [`counterexample.md`](counterexample.md), [`positive.md`](positive.md): the same two proofs in the usual mathematical style.
  They were written first. They explain the ideas and do not use Lean. They are not needed to check that #1167 is independent.
* [`zfc-results.md`](zfc-results.md): what can be proved about #1167 in ZFC alone, with positive answers to Problems 40.4 and
  40.6(ii) of the 1984 book. Not used by the main result, and not formalized.
* [`notes/`](notes/): the reports of the independent AI referees, verbatim, with an [index](notes/README.md). Reviews 8–13 are about `proof.md` and the Lean project; [`response8-13.md`](notes/response8-13.md) says what was changed after them.
* [`checks/`](checks/): small programs that test finite versions of combinatorial steps of the two `.md` proofs. They are
  superseded by the Lean project; see [`checks/README.md`](checks/README.md).
* [`RESEARCH.md`](RESEARCH.md): the research log: status checks, novelty search, routes that failed, reviews.

## What is new

Theorem A is new, as far as we know. It also gives a (consistent) negative answer to a question
of Erdős, Hajnal, Máté and Rado (1984, p. 144). In Theorem B only the bookkeeping and the formal proof are ours: it
rests on results of Erdős, Hajnal and Rado (1965), on the book of 1984, and on a theorem from DotCSV's
manuscript about problem #1218 (20 December 2026).

Problem #1218 is a question under GCH. GCH fails in our model, so #1218 is not decided here.

## How this was made

At the request of Juan Rusakiewicz Serna (@jrusakie), working in Claude Code:

* Claude Opus 5.6 (Anthropic) found the counterexample, put together the positive side, wrote the texts and the Lean project.
* Claude Opus 5.5 (Anthropic) found and proved the results of `zfc-results.md` and did the first part
  of the literature search.
* The key theorem of `positive.md` §3 comes from DotCSV's manuscript, whose mathematics is credited
  there to OpenAI Codex. Our file has a shorter proof under a stronger hypothesis.
* Other instances of the same Claude models acted as adversarial referees (`notes/`).

No other model family and no human expert has reviewed the work. That is the reason for the Lean project: the proofs of its theorems do not
depend on a referee. Their statements have to be read.

## Licence and citation

[Apache License 2.0](LICENSE). Copyright 2026 Juan Rusakiewicz Serna. The definition of the partition relation and the statement of the problem in
[`Partition.lean`](lean/Erdos1167/Partition.lean) are copied from Formal Conjectures, copyright 2026 The Formal Conjectures Authors, under the same
licence. Quotations belong to the authors of the works cited. To cite this repository, see [`CITATION.cff`](CITATION.cff).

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
- [Ma78] M. Magidor, *Changing cofinality of cardinals*, Fund. Math. 99 (1978) 61–71.
- [La78] R. Laver, *Making the supercompactness of κ indestructible under κ-directed closed forcing*, Israel J. Math. 29 (1978) 385–388.
- [Je72] R. B. Jensen, *The fine structure of the constructible hierarchy*, Ann. Math. Logic 4 (1972) 229–308.
- [Ca19] M. Carneiro, *The type theory of Lean*, Master thesis, Carnegie Mellon University, 2019.
  [Repository](https://github.com/digama0/lean-type-theory).
- [D] DotCSV, *Walks and a partition problem at singular cardinals*, manuscript, 20 December 2026.
  [Folder on GitHub](https://github.com/dotcsv/ErdosProblems/tree/main/problems/1218).
