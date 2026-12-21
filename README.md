# Erdős Problem #1167: a stepping-up lemma for ordered sets, and what it settles

Problem #1167 (Erdős–Hajnal–Rado) asks the following. Let `2 ≤ r < ω`, let `λ` be an
infinite cardinal, `γ ≥ 2`, and let `κ_α > r` (`α < γ`) be cardinals. Does
`2^λ → (κ_α+1)^{r+1}_{α<γ}` imply `λ → (κ_α)^r_{α<γ}`? (Cardinal addition, so `κ+1 = κ`
for infinite `κ`.)

Sources: [erdosproblems.com/1167](https://www.erdosproblems.com/1167); `erdos_1167` in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures); EHR65 §13;
ErHa71 Problem 2; EHMR84 Ch. IX.

The question is open. This repository contains a new lemma, the partial results that follow
from it, and full proofs. We work with the Formal Conjectures statement (`γ ≥ 2`, every
`κ_α > r`). Everything is in ZFC.

## What is new

1. **Theorem A (order stepping-up).** Let `λ, κ_0, κ_1` be infinite. Suppose a linear
   order of size `≥ λ` has no well-ordered subset of size `κ_0` and no conversely
   well-ordered subset of size `κ_1`. Then `2^λ ↛ (κ_0, κ_1)^3`.
   - No regularity is needed.
   - The Negative Stepping-up Lemma of EHMR84 (Lemma 24.1 a)) needs a regular infinite
     target.
2. **Theorem C.** Let `κ` be singular with `cf κ ↛ (cf κ)^2_2`, that is, `cf κ` is neither
   `ω` nor weakly compact. Then for every `λ ≤ 2^{<κ}`:
   - `2^λ ↛ (κ)^3_2`;
   - `2^λ ↛ (κ, 5)^4`.

   This is new for `λ = 2^{<κ} > κ` with `2^{2^ν} < 2^{2^{<κ}}` for every `ν < κ`; for the
   other `λ` both relations were known. The closest known result, EHMR84 Corollary 25.9
   (p. 145), gives `2^{2^{<κ}} ↛ (κ, κ, (4)_ρ)^3`, with `ρ` extra colours.
3. **Corollary D.** In ZFC:
   - `2^{2^{<ℵ_{ω_1}}} ↛ (ℵ_{ω_1}, ℵ_{ω_1})^3`;
   - `2^{2^{<ℵ_{ω_1}}} ↛ (ℵ_{ω_1}, 5)^4`.

   These are EHMR84 Problems 40.4 and 40.6(ii). The book (1984) lists them as open, under
   extra assumptions that Corollary D does not need.

## What it settles in #1167

* **`r = 3` (Theorem 9).** The implication holds, except possibly in one configuration
  (★★):
  - the only infinite target `κ` is singular with `cf κ = ω` or `cf κ` weakly compact;
  - `γ = 2` and the other target is 4;
  - `λ = 2^{<κ} > κ`, and `2^{2^ν} < 2^{2^{<κ}}` for every `ν < κ`.

  Before Theorem C, this configuration allowed every singular `κ` (EHMR84 Theorem 41.1,
  "Exception 2"). What is new here is exactly that configuration with
  `cf κ ↛ (cf κ)^2_2`; the rest of `r = 3` was known.
* **`r = 2` (Corollary F).**
  - If two targets are `≥ κ`, with `κ` singular and `cf κ ↛ (cf κ)^2_2`, the implication
    holds for every `λ ≤ 2^{<κ}`. This is new for `λ = 2^{<κ}` in the region of Theorem C;
    smaller `λ` were known.
  - The two-colour case `(κ, κ)` holds for every singular `κ` and every `λ`.
* **Literal reading (classical, Prop. 1).** If some `κ_α > λ`, the premise fails, so only
  `κ_α ≤ λ` matters.

Everything else in [`proof.md`](proof.md) is known (with the source) or an easy combination
of known results, and is labelled so.

## What remains open

* `r = 3`: configuration (★★). For `κ = ℵ_ω` it is the setting of EHMR84 Problem 40.6(i),
  which is linked to Hajnal's conjecture `2^{<ℵ_ω} → (ℵ_ω, 4)^3`. That conjecture is
  recorded as open in a remark on the page of #1219; #1219 itself, the pair relation
  `2^{<ℵ_ω} → (ℵ_ω)^2`, is Shelah's theorem.
* `r = 2`: one singular target with infinitely many finite colours. This contains EHMR84
  Problem 25.8 (= #1218), which is open under GCH. DotCSV proved #1218 under GCH plus a
  square principle (erdosproblemaday.com submission `wzv9xk`).

## Files

* [`proof.md`](proof.md): statements and proofs.
  - Each step is labelled *demostrado* (proved), *citado* (quoted, with page) or
    *heurístico*.
  - Each result is labelled *known*, *easy* or *new*.
* [`checks/theorem_a_finite.py`](checks/theorem_a_finite.py): a finite sanity check of
  the proof of Theorem A. It needs Python 3 and nothing else.
* [`RESEARCH.md`](RESEARCH.md): the research log. It covers status checks, the novelty
  search, the routes that failed and the reviews.
* [`notes/`](notes/): the reports of the independent referees.
* [`COMPROBACIONES.md`](COMPROBACIONES.md): checks that need no mathematics (in Spanish).

## How to run the check

```
python3 checks/theorem_a_finite.py                # about 1 second
python3 checks/theorem_a_finite.py --exhaustive   # about 5 minutes
```

Both runs should end with `all assertions passed`.
- The quick run checks 11,600 random homogeneous sets.
- The exhaustive run also checks all 18,480,192 homogeneous sets for strings of length 3.

A finite check is not a proof. It tests the steps of the argument on finite analogues.

There is no Lean formalization yet.

## How this was made

Claude Opus 5.5 (Anthropic) did the research, the proofs, the literature search and the
write-up. It worked in Claude Code at the request of Juan Rusakiewicz (@jrusakie).

Each version of `proof.md` was reviewed by a separate Claude Opus 5.5 instance acting as an
adversarial referee (`notes/`), and every reported problem was addressed. No other model
family was available for review. The work has not been reviewed by human experts.

## References

- [EHR65] P. Erdős, A. Hajnal, R. Rado, *Partition relations for cardinal numbers*, Acta
  Math. Acad. Sci. Hungar. 16 (1965) 93–196.
  [Scan](https://users.renyi.hu/~p_erdos/1965-14.pdf).
- [ErHa71] P. Erdős, A. Hajnal, *Unsolved problems in set theory*, Proc. Sympos. Pure Math.
  XIII Part I (1971) 17–48. [Scan](https://users.renyi.hu/~p_erdos/1971-28.pdf).
- [EHMR84] P. Erdős, A. Hajnal, A. Máté, R. Rado, *Combinatorial set theory: partition
  relations for cardinals*, North-Holland / Akadémiai Kiadó, 1984.
  [Scan at the MTA library](https://real-eod.mtak.hu/15973/) (PDF page = book page + 2).
