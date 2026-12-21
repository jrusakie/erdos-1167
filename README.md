# Erdős Problem #1167 (the negative stepping-up lemma): partial results

Let `2 ≤ r < ω`, let `λ` be an infinite cardinal, `γ ≥ 2`, and let `κ_α > r` (`α < γ`) be
cardinals. Erdős, Hajnal and Rado asked whether `2^λ → (κ_α+1)^{r+1}_{α<γ}` implies
`λ → (κ_α)^r_{α<γ}` (cardinal addition, so `κ+1 = κ` for infinite `κ`).
Sources: [erdosproblems.com/1167](https://www.erdosproblems.com/1167); `erdos_1167` in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures); EHR65 §13.1;
ErHa71 Problem 2; EHMR84 §24.

We work with the statement `erdos_1167` (`γ ≥ 2`, every `κ_α > r`). The question remains
open; this repository contains partial results. Everything is in ZFC unless stated.

## Results

Full statements, proofs and references: [`proof.md`](proof.md). Each step there is
labelled *demostrado* (proved), *citado* (quoted, with page) or *heurístico*. Each result
is also labelled *known*, *easy* (a short combination of known results) or *new*.

1. **Literal reading (classical, Prop. 1).** If some `κ_α > λ`, the hypothesis is false
   (EHR65 Theorem 11), so only `κ_α ≤ λ` matters.
2. **`r = 3` (new, Theorem 9).** The implication holds for `r = 3` except possibly in one
   configuration (★):
   - exactly one infinite target `κ`, which is singular and not a strong limit;
   - finitely many colours;
   - `λ = 2^{<κ} > κ` with `2^{<κ}` not attained.

   The new ingredient is Theorem 6: `2^κ ↛ (κ,5)^4` for every singular `κ`. This is EHR65
   Theorem 13 (which assumes GCH) proved without GCH. In particular the implication holds for
   every `r ≥ 3` whenever every singular cardinal is a strong limit or has `2^{<κ}` attained,
   e.g. under GCH. (★) is not vacuous; for `κ = ℵ_{ω_1}` it contains EHMR84 Problem 40.6(ii).
3. **`r = 2`, exactly one infinite target, singular (new, Theorem 13).** ErHa71 call this "the
   most difficult case". Let `μ` be the number of finite targets.
   - The hypothesis forces `λ ≤ sup_{ν<κ} ν^μ` (Lemma 11).
   - This reduces the problem to two known relations: `λ ≤ 2^μ` (EHMR84 (11), p. 142) and
     `λ = κ` (EHMR84 Cor. 25.7).
   - Settled cases, in ZFC: `κ = ℵ_ω` with countably many finite colours; every strong limit
     `κ` with `cf κ ≤ 2^μ`; more generally `cf κ ≤ 2^μ` with `ν^μ < κ` for all `ν < κ`.
   - Under GCH: `cf κ ≤ μ^+`.
   - The remaining cases contain #1218 (= EHMR84 Problem 25.8).
4. **`r = 2`, other cases (easy, Theorem 5 and Prop. 14).**
   - Exactly one infinite target, which is regular: settled. This case is not among the
     cases listed in EHMR84 Lemma 24.1.
   - Several infinite targets, all singular: some cases settled.
5. **Why a complete answer is out of reach (Prop. 16).** A positive answer to #1167 would
   imply three relations left open in EHMR84: Problem 25.8 (= #1218), Problem 40.4 and
   Problem 40.6(ii). The premises of the last two are proved in ZFC.

## How to check

- [`COMPROBACIONES.md`](COMPROBACIONES.md) (in Spanish): checks that need no mathematics.
  It covers the status pages, and for every citation the page and a literal quote.
- [`notes/`](notes/): the reports of the two independent referees.
- [`RESEARCH.md`](RESEARCH.md): the research log. It includes the status checks, how
  novelty was checked, the routes that failed and why.

There is no Lean formalization. The results rest on the Erdős–Hajnal–Rado machinery of
EHR65 §13 (the sets `K_{t…t}`, 13.6, 13.7) and on cardinal arithmetic with singular
cardinals. Neither is available in Mathlib, so a faithful formalization would be a project
of its own.

## How this was made

The research, the proofs, the literature search and the write-up were done by Claude Opus
5.5 (Anthropic), working in Claude Code, at the request of Juan Rusakiewicz (@jrusakie).
Each version of `proof.md` was reviewed by a separate Claude Opus 5.5 instance acting as an
adversarial referee (`notes/`), and every reported problem was addressed. The work has not
been peer reviewed by humans.

## References

- [EHR65] P. Erdős, A. Hajnal, R. Rado, *Partition relations for cardinal numbers*, Acta
  Math. Acad. Sci. Hungar. 16 (1965) 93–196.
  [Scan](https://users.renyi.hu/~p_erdos/1965-14.pdf).
- [ErHa71] P. Erdős, A. Hajnal, *Unsolved problems in set theory*, Proc. Sympos. Pure Math.
  XIII Part I (1971) 17–48. [Scan](https://users.renyi.hu/~p_erdos/1971-28.pdf).
- [EHMR84] P. Erdős, A. Hajnal, A. Máté, R. Rado, *Combinatorial set theory: partition
  relations for cardinals*, North-Holland / Akadémiai Kiadó, 1984.
  [Scan at the MTA library](https://real-eod.mtak.hu/15973/) (PDF page = book page + 2).
