# Review 8: the passage from V0 to V = V0[g] (proof.md, sections 3 and 4.1-4.5)

Independent AI referee. The earlier reviews, the research log and the submission folder were not read.

## Verdict

The passage is correct. Every field of `CohenExtension` holds in `V`, and every hypothesis of `theorem_V` holds in `V`. No fatal or
serious error was found. There are three minor points (one false description of a Lean type, which makes one sentence of 4.4 wrong
as written; one citation that does not cover Lean 4; one mismatch between the announced and the used large cardinal hypothesis)
and two nits. Exact replacement texts are given.

## How it was checked

* By hand: each field was read inside `V` and derived from the `V0` theorem plus genericity (table below).
* In Lean, in scratch files outside the repository (all accepted, only the three standard axioms):
  * axioms of `theorem_V`, `ground_step`, `forces_isGen`, `ground_rows`, `exists_highCof_gt`, `frames_nonempty`, `directed_closed`:
    `propext`, `Classical.choice`, `Quot.sound`. No compiled file is older than its source; no `sorry` in the sources;
  * claim (3) of 4.3, relative to an arbitrary family `M` of subsets of the forcing ("the sets of the ground model");
  * the last clause of `step`, derived from `ForcesCaptures` relativised to a set `P0` of conditions ("the conditions of `V0`"), a
    filter that meets the dense sets in `M`, and the transport of names described in finding 1;
  * the transport of names itself, and two equivalent but different elements of `Cond B c`.

  These files treat "belongs to `V0`" as a hypothesis (`M`, `P0`); they do not prove absoluteness, which was checked by hand.
* The wording of Laver's theorem and of the scope of Carneiro's soundness proof was compared with later papers (secondary sources;
  the 1978 paper and the 2019 thesis were not opened).

## The model V0 and the forcing

* Laver: in `V0`, `lam` is supercompact and stays so after any `lam`-directed closed set forcing. `directed_closed` proves exactly this property (every
  directed set of fewer than `lam` conditions has a lower bound; the empty set is included). The preparation has size `lam`, so the
  `theta_n` survive. The Lean type `Cond B #L` has size at most `2^|K| < theta_0`, so they survive this forcing too.
* `Supercompact L` in `V` (for all `X` of rank `< theta_0`): for `|X| >= lam` a normal fine measure on `P_lam(X)`, moved to `Set X`; for `|X| < lam`
  the principal ultrafilter at `X` works (checked in Lean). `lam` is regular, uncountable, strong limit, and an initial ordinal (`hLi`).
* (1): `lam`-closed forcing adds no functions from sets of size `< lam` to `V0`. A subset `S` of a set of `V0` with `|S| < lam` in `V` is in `V0`:
  apply (1) to an enumeration of `S` by an ordinal `< lam`. It has size `< lam` in `V0` too.
* (2): the relation in the proof is monotone, functional and dense, it is in `M` by definability of forcing, and the truth lemma gives `q` in `G`.
  Correct. (3): correct.

## Hypotheses of the V0 theorems

| Theorem | Instance | Hypotheses |
|---|---|---|
| `frames_nonempty` | `W = W_3 = K` | `W_3` infinite and initial; `#W_3 <= #K`, `#W_3 <= #B`, `#L <= #B`: all true |
| `exists_highCof_gt` | `W = W_n`, any `eta` | `W_n = (nu_n)^+` regular, initial, `lam < nu_n^+`: true |
| `ground_rows` | `row` | injective `K x L -> B`: exists since `#K * #L = #K = #B`; the field uses the curried map |
| `forces_isGen` | `W = W_n` | `lam` regular and initial, `pt` a frame: true; no hypothesis on `W_n` |
| `ground_step` | `W = W_{n+1}`, `W' = W_n`, `nu = nu_n`, `nu' = nu_{n+1}` | `2^(2^lam) <= nu_n` for all `n`; `expn nu_n 5 = nu_{n+1}`; `#W_{n+1} = succ nu_{n+1}`, `#W_n = succ nu_n`: true |

`frames K L B (W n)` is empty for `n >= 4` (no embedding into `K = W_3`); the fields for such `n` are vacuous. Fine.

## The fields of `CohenExtension`, read in V

`K`, `L`, `B`, `W_n` and their orders are in `V0`, and well-foundedness is absolute. `Finset X` is the same set in `V0` and `V`. `IsFrame`, `SamePos`, `Dec`, injectivity
and strict monotonicity are absolute. In `V` no cardinality of `W_n` or `K` is used, so preservation of cardinals above `lam` is not needed.

* `dir`: true for a filter.
* `small`: `S` in `V` is in `V0` by (1); `p.dom ∪ S` is small. Holds.
* `row_ne`: the dense set is in `V0`. Holds.
* `nonempty`, `lim`: hold; for `HighCof`, see finding 4.
* `gen`: `Z` is in `V0`; there are fewer than `lam` pairs `(v, x)` with `v ⊆ Z ∪ {y}`, `|v| <= 2`, `x < d`, so the restriction of `r` is in `V0`; extend it by
  `False`. The dense set given by `forces_isGen` is in `V0`. Holds.
* `step`: (2) is applied with `X = Finset K x L`, `S = L`. The first three clauses are absolute (the second needs `HighCof` from `V0` to `V`). The fourth is
  (2) for `f'[t]`. For the last one, the set of `q` with (4) is in `V0` and dense; for `q' <= q` in `g` with equal bits, the property is
  inherited by every `q1 <= q'`, and (3) gives `q''` in `g`. The quantifiers match the field exactly. Holds, after finding 1.

## Findings

### 1 (MINOR). `Cond B #L` is not a set of partial functions, and it is not the same in V0 and in V

Text (4.2): "`Cond B λ` is the set of all partial functions from `B` to `{0,1}` with a domain of size `< λ`". In Lean a condition is a pair
`(dom, val)` where `val : B → Prop` is total. So `Cond B #L` computed in `V` has new elements, for example `(∅, val)` where `val` is the generic function.
The field `step` asks for `Fd : Finset (W n) → L → PName (Cond B #L) L` with the preorder of `V`, and a `PName` has to be defined and dense at all conditions of `V`. The names
`c (f'[t]) a` from (2) are names over the preorder of `V0`. So "Let `Fd t a = c (f'[t]) a`" is not of the right type.

The repair is easy. By (1), for each condition `p` of `V` there is a condition `p0` in `V0` with the same domain and the same values on it; so `p <= p0 <= p`. Let `Fd t a` force `s` at
`p` if some `p0` in `V0` with `p <= p0` has `(c (f'[t]) a).forces p0 s`. This is a `PName` in `V`, and it agrees with `c (f'[t]) a` on `V0`. Since `g` contains only conditions of `V0`, and the
field quantifies only over `q, q', q''` in `G`, nothing else changes. (Checked in Lean, with the last clause of `step`.) The passage from `V` to `W` has no such
problem, because there the forcing `P` is a parameter of the structure.

Suggested text for the end of 4.2: "(In Lean a condition is a pair `(dom, val)` with a total `val : B → Prop`, of which only the restriction to `dom` matters. So `V` has more
conditions than `V₀`; but by (1) every condition `p` of `V` is equivalent to a condition `p₀ ∈ V₀`, that is, `p ≤ p₀ ≤ p`. A `PName` `τ` of `V₀` becomes a `PName` of `V` with the same values on
`V₀`: let `p ⊩ s` if `τ.forces p₀ s` for some `p₀ ∈ V₀` with `p ≤ p₀`. We do not distinguish the two.)"

### 2 (MINOR). The soundness theorem that is quoted is about Lean 3

Section 3 derives the soundness of the Lean 4 project from Carneiro's thesis of 2019. The same author writes later (Lean4Lean, arXiv 2403.14064v2, introduction) that in Lean 4 "nested inductive types and η for structures
significantly impact the theory, and as a result the soundness proof from (Carneiro, 2019) is no longer directly applicable", and points to Ullrich (2023) for some of the changes. No doubt about the result
follows from this: both features are valid in the set-theoretic model. But the citation, as it stands, does not prove what is claimed.

Suggested text: "By Carneiro (*The type theory of Lean*, 2019, for Lean 3), if ... of `Type n` as `V_{θ_n}`. The additions of Lean 4 (nested inductive types, η for structures) are not covered by that proof, but they hold in the same
interpretation; see Carneiro, *Lean4Lean*, arXiv 2403.14064, and the references there."

### 3 (MINOR). The announced hypothesis is weaker than the one that is used

The title and Theorem A say "if a supercompact cardinal is consistent". The proof in this file uses (H), which is strictly stronger: under the theory in (H), `V_{θ₀}` is a model of "ZFC + there is
a supercompact cardinal", so the consistency of the latter does not give (H) (Gödel). The text admits that (H) is used, and refers to `counterexample.md` for the weaker hypothesis; that proof is not the one that Lean checks.
Also, section 3 says that the models "below" have the cardinals `θ_n`, but the application of Theorem B in `L` needs them too, and this is not said. It is true under (H): inaccessible cardinals are
inaccessible in `L`.

Suggested text for Theorem A: "**Theorem A.** If (H) of section 3 holds (a supercompact cardinal with infinitely many inaccessible cardinals above it is consistent), then ...; `counterexample.md` gives a proof, not checked in Lean, from a supercompact
cardinal alone." After "So `Statement` holds there": "(To apply Lean literally, take `L` of a model as in (H) below; the `θ_n` are inaccessible in `L`. `positive.md` is an ordinary proof in ZFC.)"

### 4 (NIT). `HighCof` is transferred in both directions, and one use is silent

`gen` uses `V` to `V0`, and `lim` and the second clause of `step` use `V0` to `V`; `step` does not mention it. Suggested sentence in `lim`: "So `HighCof L y` holds in `V₀` if and only if it holds in `V`: by (1) the small subsets of `W_n`
are the same in both models. This is also used in `gen` and `step`."

### 5 (NIT). The list of tools is incomplete

The introduction says that the [text] steps use only that a generic filter meets dense sets, closure, and four quoted theorems. The proof of (2) also uses the forcing theorem (truth and definability). Suggested: add "the
forcing theorem". In the same proof, "Fix `s₀ ∈ S`" needs `S ≠ ∅`; if `S = ∅` then `X = ∅` and there is nothing to prove.

## Not checked

Section 5 (from `V` to `W`), except (2) and (3); whether `Statement`, `Square`, `CoherentSeq` and `Forces` express what the text says; the proofs inside the Lean files (left to
the kernel; no full rebuild and no external checker was run); `counterexample.md` and `positive.md`; the original papers of Laver, Gödel and Jensen; novelty.
