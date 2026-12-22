# Erdős Problem #1167 is independent of ZFC (if supercompact cardinals are consistent)

This file states the result and lists every step of the proof, with its status and the place where
it is proved. The proofs are in two files:

* [`counterexample.md`](counterexample.md): the implication can fail, already from pairs to triples.
* [`positive.md`](positive.md): the implication can hold for all parameters.

Status of a step: **demostrado** = proved in the file, in full; **citado** = quoted from the
literature, with statement number and page; **heurístico** = explanation only. No step of the proof
is heuristic.

## 1. The question

Let `2 ≤ r < ω`, let `λ` be an infinite cardinal, `γ ≥ 2`, and let `κ_α > r` (`α < γ`) be cardinals.
Problem #1167 (Erdős, Hajnal and Rado) asks whether

> `2^λ → (κ_α+1)^{r+1}_{α<γ}` implies `λ → (κ_α)^r_{α<γ}`.

This is the formal statement `erdos_1167` in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1167.lean).
`+` is cardinal addition, so `κ+1 = κ` for infinite `κ`. In contrapositive form it is the *negative
stepping-up lemma* without its restrictions:

> (NSU)  if `λ ↛ (κ_α)^r_{α<γ}`, then `2^λ ↛ (κ_α+1)^{r+1}_{α<γ}`.

**Literal reading.** If one allows `γ = 1` or `κ_α = r`, there are known trivial counterexamples, with
a target larger than `λ`; the Formal Conjectures file describes them (with a Lean proof for `γ = 1`). With `γ ≥ 2` and all `κ_α > r`,
targets larger than `λ` do no harm: then (NSU) holds, because `2^λ ↛ (λ^+, r+2)^{r+1}` (`positive.md`,
(K5)). We settle the version with `γ ≥ 2` and `κ_α > r`.

## 2. The answer

**Theorem A** (`counterexample.md`, Theorem 1 and Corollary 2). Let `λ` be a supercompact cardinal. In
some forcing extension, `λ` is a singular strong limit cardinal of uncountable cofinality and

* `λ ↛ (λ, (3)_ω)²`,
* `2^λ → (λ+1, (4)_ω)³`, where `λ+1` is an order type.

So (NSU) fails there for `r = 2`, `γ = ω`, `κ_0 = λ` and `κ_n = 3` for `1 ≤ n < ω`.

**Theorem B** (`positive.md`, Theorem 3). Assume GCH, and `□_κ` for every singular cardinal `κ` whose
cofinality is the successor of a singular cardinal. Then (NSU) holds for all parameters. In
particular, it holds for all parameters if `V = L`.

**Corollary** (`positive.md`, Corollary 4). ZFC does not refute the statement of #1167. If "ZFC + there
is a supercompact cardinal" is consistent, ZFC does not prove it either, not even for `r = 2`,
`γ = ω`.

**Two by-products.**
* Under the same consistency assumption, ZFC does not prove that the condition `2^ρ ≥ cf κ` in
  EHMR84 Corollary 25.7 can be replaced by `cf κ ↛ (cf κ,(3)_ρ)²` for singular `κ`. The authors ask
  this on p. 144.
* Under GCH, (NSU) for all parameters is equivalent to a conjecture of Erdős, Hajnal and Rado from
  1965 (`positive.md`, Proposition 5). Its first case is problem #1218.

**What stays open.** Whether (NSU) can fail under GCH; #1218 is the first case of this question. GCH
fails in the model of Theorem A. Also which cases of (NSU) are theorems of ZFC;
[`zfc-results.md`](zfc-results.md) lists what we know.

## 3. The steps of Theorem A (`counterexample.md`)

| Step | Status | Where |
|---|---|---|
| Laver's indestructibility; Solovay on GCH above a strongly compact cardinal; extension of `λ`-complete filters; Erdős–Rado theorem | citado | (F1)–(F4) |
| `μ^+ ↛ (μ^+,(3)_{cf μ})²` if `μ` is singular and `2^μ = μ^+` | citado: EHMR84, Theorem 20.2, p. 110 | (F5) |
| A coherent sequence of normal ultrafilters with `o(λ) = χ` | citado (Mitchell, Solovay, Magidor); demostrado for convenience | (F6) |
| Magidor's forcing: Prikry property, club, chain condition, factoring | citado: Benhamou–Gitik, arXiv 2009.12774, §1; Magidor 1978 | (F7.1), (F7.2)(a), (F7.3)–(F7.5) |
| When is `q⌢B` in the generic filter? | demostrado | (F7.2)(b) |
| The model: `V_0`, `P = Add(λ, ℶ_{20}(λ))`, `V = V_0[g]`, `W = V[G]`; choice of `μ` and `χ = μ^+` | demostrado from (F1), (F2), (F5) | 2.1–2.4 |
| Pure decision: small names are decided up to a name in `V_λ` | demostrado from (F7) | 2.5 |
| In `W`, `λ` is a singular strong limit cardinal, `2^λ = κ`, and `λ ↛ (λ,(3)_ω)²` | demostrado | 2.6 |
| Frames: disjoint supports for all triples, by Erdős–Rado for 6-tuples | demostrado from (F4) | 3.1–3.3 |
| Genericity | demostrado | 3.4 |
| Ultrafilters that converge to a limit point; Transfer to a finer frame | demostrado from (F3) | 4.1–4.4 |
| Three layers of names; typical points | demostrado | 5.1–5.5 |
| The set `T_b` is unbounded for all large `b` | demostrado | 6.1 |
| The branches, the clusters, the 0-homogeneous set of type `λ+1` | demostrado | 6.2–6.4 |
| Failure of (NSU) | demostrado | 6.5 |

## 4. The steps of Theorem B (`positive.md`)

| Step | Status | Where |
|---|---|---|
| `r ≥ 4`; all targets finite; other known cases of the Negative Stepping-up Lemma | citado: EHMR84, Lemma 24.1, p. 132 | (K1), (K5), (K6) |
| One infinite regular target, `r = 2` | citado: Erdős–Hajnal–Rado 1965, Lemma 5E, p. 127 | (K2) |
| `2^κ ↛ (κ,(4)_ρ)³` if `2^ρ ≥ cf κ` | citado: EHMR84, Corollary 25.7, p. 144 | (K3) |
| `2^κ ↛ (κ,5)⁴` for singular `κ` | citado: EHMR84, Corollary 19.8 (15), p. 109, and Theorem 25.1 (4), p. 138 | (K7) |
| Erdős–Rado, Erdős–Dushnik–Miller, Ramsey | citado | (K4) |
| Ramification, transfer between `κ` and `cf κ`, three colourings of the pairs of `τ^+` | demostrado (known results) | 1.1–1.4 |
| `r = 2` under GCH, with one possible exception (E) | demostrado from (K1)–(K5) | Theorem 2.1 |
| `r = 3` under GCH | demostrado from (K1), (K4)–(K7) | Proposition 2.2 |
| The exception (E) under `□_κ` | demostrado in full; the theorem and the idea are from DotCSV's manuscript on #1218 | Theorem 3.1 |
| Theorem B and the equivalence with the conjecture of 1965 | demostrado | §4 |
| GCH and `□_κ` hold in `L` | citado: Jensen 1972 | Corollary 4 |

## 5. What is new

* **New:** Theorem A, its proof, and hence the independence. We found no earlier result of this kind
  for the relation of #1167; the search is described in [`RESEARCH.md`](RESEARCH.md) §2. Komjáth's survey
  of the Erdős–Hajnal list (2025) records only the cases of EHMR84, Lemma 24.1.
* **Known for a sister question.** For the relation with square brackets (Problem 17 of the 1971 list),
  Erdős and Hajnal noted in 1974 that a positive answer cannot be proved, even with GCH, and expected a
  general stepping-up lemma in `L` (*Unsolved and solved problems in set theory*, p. 274).
* **The method has antecedents.** Dobrinen and Shelah (arXiv 2209.11226) add Cohen subsets and then a
  Prikry sequence to get the Halpern–Läuchli theorem for trees whose height is a singular cardinal of
  countable cofinality; they build on earlier work of Shelah at a measurable cardinal. That paper has
  no partition relation for triples, and we found no earlier use of the method for them.
* **Not new:** the ingredients of Theorem B. Under GCH, Erdős, Hajnal and Rado settled in 1965 all
  relations except one type (EHMR84, p. 233 and Exception 3, p. 260). The remaining type was derived
  from square principles in DotCSV's manuscript of 20 December 2026. Only the bookkeeping is ours.

## 6. How it was checked

Independent AI referees read both files and tried to break them; their reports are in
[`notes/`](notes/). Some programs in [`checks/`](checks/) test finite versions of the combinatorial
steps. They do not replace reading the proof. No human expert and no other model family has reviewed the work.
