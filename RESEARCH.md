# Erdős Problem #1167 (negative stepping-up lemma): research log

Rigorous statements and proofs are in [`proof.md`](proof.md). This file is the log:
status checks, sources, the landscape, the routes tried and why each one stops.

## 0. Problem

Let `2 ≤ r < ω`, let `λ` be an infinite cardinal, `γ ≥ 2`, and let `κ_α > r` (`α < γ`)
be cardinals. Does `2^λ → (κ_α+1)^{r+1}_{α<γ}` imply `λ → (κ_α)^r_{α<γ}`?
Here `+` is cardinal addition, so `κ+1 = κ` for infinite `κ`.

This is the formal statement `erdos_1167` in Formal Conjectures (`γ ≥ 2`, `κ α > r`).
Contrapositive form, used throughout:

> **NSU(λ, r, κ̄):** if `λ ↛ (κ_α)^r_{α<γ}`, then `2^λ ↛ (κ_α+1)^{r+1}_{α<γ}`.

Sources: erdosproblems.com/1167; [ErHa71, p. 20, Problem 2]; [EHMR84]; [EHR65, §13–15];
Komjáth, *The Erdős–Hajnal problem list*, BSL 2025 (paywalled, not read).

## 1. Status checks

| Date (UTC) | Where | Result |
|---|---|---|
| 2026-12-21 ~16:00 | erdosproblems.com/1167 | Open. Last edited 2026-09-01. 0 proof claims, 3 archived comments (Zeraoulia ×2, Bloom), comments suspended. No "Recent developments". |
| 2026-12-21 ~16:00 | erdosproblemaday.com/submissions | 746 received, 200 published, none for #1167. `/report/1167` returns 404. |
| 2026-12-21 ~16:00 | mathmining.xyz | Leaderboard reads erdosproblemaday verdicts. No entry for #1167 seen (per-problem data is loaded by script). |
| 2026-12-21 ~16:00 | GitHub | Only stubs/templates. `mathdb-lean/problems` has E1167 challenge stubs, `lean4human` has a template, `rjwalters/lean-genius` has empty notes, the plasma-ai wiki lists it as open. `bjrtx/ordinal-step-up` covers ordinal stepping-up only. `mnn31/erdos-lean` proves only the finite-target variant. |
| 2026-12-21 ~18:00 | erdosproblems.com/1218, /1219 | #1218 (corrected statement, target `ℵ_{ω_{ω+1}}`) is open. Its one proof claim addressed an earlier mis-transcribed statement (comment by E. Li, 2026-09-03). #1219: Shelah proved the `(ℵ_ω)^2` question; Hajnal's 3-dimensional conjecture is still open. |

## 2. Landscape (before this work)

[EHMR84] (as listed on erdosproblems.com) proves NSU when:
1. all `κ_α` are finite;
2. `κ_0, κ_1` are infinite and `κ_0` is regular;
3. `r ≥ 3` and `κ_0` is infinite and regular;
4. `r ≥ 3` and `κ_0, κ_1` are infinite;
5. `r ≥ 4` and `κ_0` is infinite.

These are EHR65 Lemmas 5A–5D plus the finite case. In EHR65 the exponent is our `r+1`.

[ErHa71, p. 20] say that the hardest case is `r = 2`, one singular target and all others
finite: "we cannot prove the statement even assuming G.C.H. (see Problem 1)". Problem 1
there is erdosproblems #1218.

Left open by the list above:

* `r = 2`: every infinite target singular, or exactly one infinite target (even a regular
  one; that case is not on the list).
* `r = 3`: exactly one infinite target, and it is singular.

## 3. Findings

### 3.1 Literal reading (size obstruction): settled, classical

With `γ ≥ 2` and all `κ_α > r`, if some `κ_α > λ` then the hypothesis
`2^λ → (κ_α+1)^{r+1}` is false, by EHR65 Thm 11: `2^λ ↛ (λ^+, r+2)^{r+1}`. So the
implication holds vacuously, and only `κ_α ≤ λ` matters. Zeraoulia's forum remark that the
hypothesis "might still hold non-vacuously" is wrong in this setting; Bloom's comment is
right. This is classical and claimed as nothing new. See proof.md, Prop. 1.

### 3.2 A complete solution contains #1218 (why the emerald is out of reach)

Assume GCH and let `κ = ℵ_{ω_{ω+1}}`. Then `cf κ = ℵ_{ω+1}` and
`ℵ_{ω+1} ↛ (ℵ_{ω+1}, (3)_{ℵ_0})^2` (EHR65, under `2^{ℵ_ω} = ℵ_{ω+1}`). Lifting along
`cf κ`-many blocks gives `κ ↛ (κ, (3)_{ℵ_0})^2`. A ZFC proof of #1167 would then give
`κ^+ = 2^κ ↛ (κ, (4)_{ℵ_0})^3`, which is exactly the open problem #1218 (EHR65 p. 131
Problem 2; ErHa71 Problem 1; EHR's conjecture "(5) is false when (6) holds").

A negative answer would need a model with `2^λ → (κ,(4)_μ)^3` and `λ ↛ (κ,(3)_μ)^2`.
Under GCH this can only happen in the EHR (6)-cases, i.e. refuting EHR's conjecture. No
technique for such positive relations is known; see §4.

Conclusion: a complete solution means settling #1218, a 60-year-old open problem.
Following the instructions, the routes below were tried and documented before moving to
partial results.

### 3.3 New partial results (proved in proof.md)

* **Theorem A (`r = 2`, a regular infinite target).** NSU holds whenever `r = 2` and some
  infinite `κ_α` is regular. The new case is exactly one infinite target, which is regular.
  - Finitely many finite colours: trivial by Erdős–Dushnik–Miller + Ramsey.
  - Infinitely many: EHR Lemma 5E plus a "Hilbert hotel" re-indexing of the finite colours
    that frees a colour for the extra class `K_01` (target 4).
  - Two or more infinite targets: case 2 above.
* **Theorem B (`r = 3`).** NSU holds for `r = 3` except possibly in one configuration (★):
  - exactly one infinite target `κ`, singular and not a strong limit;
  - finitely many colours;
  - `λ = 2^{<κ} > κ` with `2^{<κ}` not attained.

  Ingredients:
  - Lemma 5D plus the Hilbert hotel (infinitely many colours, any targets);
  - an Erdős–Rado ramification bound `λ ≤ 2^{<κ}` (finitely many colours);
  - Thm 11 + Lemma 5B when `λ ≤ 2^ν` for some `ν < κ`;
  - a ZFC version of EHR65 Thm 13: `2^κ ↛ (κ,5)^4` for every singular `κ`. EHR assume GCH.

  Under GCH, or whenever `2^{<κ}` is attained or `κ` is a strong limit, (★) does not arise.
  In (★) the hypothesis says that a Hajnal-type relation `2^{<κ} → (κ,(n)_k)^3` fails. That
  relation is the open conjecture recorded at erdosproblems #1219 (for `κ = ℵ_ω`, `k = 1`,
  `n = 4`).
* **Theorem C (`r = 2`, one singular target, ZFC).**
  - Main result: if `κ` is singular and `cf κ ≤ 2^μ` (`μ` infinite), then
    `2^κ ↛ (κ,(4)_μ)^3`. This is a block product of EHR Thm 11 colourings inside blocks, and
    needs neither GCH nor strong limits; EHR's Thm 14 uses GCH.
  - Consequence for NSU: NSU holds for `r = 2`, one singular target `κ` and `μ` finite
    colours whenever `ν^μ < κ` for all `ν < κ` and `cf κ ≤ 2^μ`. This uses the ramification
    bound `λ ≤ sup_{ν<κ} ν^μ` when `λ > 2^μ`.
  - Example: `κ = ℵ_ω` with countably many finite colours is settled in ZFC.

## 4. Routes towards a complete solution and where each stops

1. **EHR-style stepping-up for a singular target** (colour triples by `f` on the two
   δ-levels, by the δ-orientation `P_t`, and by the η-pattern).
   - Regularity enters only through EHR 13.8: a `K_{tt}` set of regular size `b` contains a
     `P_0` set of size `b`.
   - For singular `κ`, "comb" sets defeat the obvious colourings. A comb is a spine of
     length `cf κ` with subtrees of sizes cofinal in `κ` hanging off it. Its comparable
     splitting pairs see only a union of small `f`-0-homogeneous sets.
   - proof.md Prop. 11 gives an explicit `f` witnessing `κ ↛ (κ,(3)_{cf κ})^2`, together with
     a 0-homogeneous comb of size `κ` for the natural stepped-up colouring. With more
     structure (η-patterns, a well-order `≺`) the adversary still controls the `≺`-order
     and the free coordinates. This is heuristic and noted only as an obstruction.
2. **Block products (Theorem C).**
   - What works: split coordinates into `cf κ` blocks of size `< κ` and colour inside blocks
     with Thm 11 colourings. Cross-block triples need a triangle-free colouring of
     `[cf κ]^2` with `μ` colours, so this needs `cf κ ≤ 2^μ`.
   - Where it stops: if `θ = cf κ > 2^μ` (as in #1218), every cross-block colouring
     `g : [θ]^2 → {0} ∪ μ` with no non-zero monochromatic triangle must use the colour 0.
     Moreover, the vertices whose 0-neighbourhood is unbounded in `θ` form an unbounded set.
     - Otherwise, above some `β*`, every 0-neighbourhood is bounded. A recursion of length
       `θ` (θ regular) then builds a set of size `θ` with no 0-edge, on which `g` is a
       triangle-free `μ`-colouring. That forces `θ ≤ 2^μ`, a contradiction.
     - Such vertices are exactly the spine points that make combs (proof.md Prop. 11) come
       back.
3. **Node-dependent cross-block colourings** (letting the colour of a comparable pair
   `s ⊊ s'` depend on the node `s`, not only on its level).
   - Needed: a colouring of comparable node pairs with no non-zero monochromatic chain
     triangle, such that every 0-homogeneous wide tree is small.
   - Every attempt found reduces to a uniform bound on combs that conflicts with
     `(2^μ)^+ → (μ^+)^2_μ`. No construction found.
4. **Consistency of a counterexample.**
   - Under GCH, EHR's Theorem I decides `λ → (b)^r` outside condition (6), so a GCH
     counterexample must be a (6)-case. That would refute the EHR conjecture, i.e. give a
     positive answer to the #1218-type relation `ℵ_{β+1} → (ℵ_β,(4)_{ℵ_0})^3`.
   - Without GCH, the ramification bounds (proof.md Lemmas 6, 8) force a counterexample
     right at the Erdős–Rado threshold: `λ ≤ 2^{<κ}` (`r = 3`) or `λ ≤ sup_{ν<κ}ν^μ`
     (`r = 2`). No forcing technique for positive relations of this kind is known.
5. **The (★) gap for `r = 3`.**
   - Theorem 13 (ZFC) with the coordinates `2^{<κ}` cut into blocks of size `2^{κ_i}` fails:
     tails inside one block are only bounded by `2^{κ_i}`, which can exceed `κ`.
   - Adding inside-block 5B-colourings creates 1-homogeneous 5-sets of block pattern
     `(i,i,i,j)`.
   - Using the hypothesis colouring `f` on cross-block δ-triples loses one in the target:
     5-sets with δ-pattern `d_0 > d_1 < d_2 < d_3` are not caught.
   - Inside-block bounds at regular `κ_i^+` hold but do not add up to less than `κ`.
   - Settling (★) seems to need either Hajnal's conjecture or a new construction.

**Decision (2026-12-21).** Routes 1–5 are stuck: each one either needs to solve #1218
(open since 1965) or a new technique for positive relations. Per the instructions, the
partial results (rubies) are written up as separate submissions.

## 5. Log

* 2026-12-21 16:00: status checks (table above); sources downloaded (EHR65, ErHa71,
  ErHa74, Erdős–Rado 1956, de Graaf thesis). Komjáth 2025 is paywalled.
* 16:30: size obstruction settled via EHR65 Thm 11 (classical); reduction to `κ_α ≤ λ`.
* 17:00: read EHR65 §13–14 in full (13.1–13.14, Lemmas 5A–5F, Thms 11–14); 13.8 found to be
  the regularity bottleneck.
* 17:30: comb obstruction for the `f`-based colourings (Route 1).
* 18:00: Theorem C (block product); ramification bound for `r = 2`; `κ = ℵ_ω` settled.
* 18:30: Theorem B (`r = 3`): Lemma 5D + Hilbert hotel; ramification `λ ≤ 2^{<κ}`;
  Thm 11 + 5B; Theorem 13 made ZFC (inside-block tail argument). Gap (★) located; linked to
  #1219.
* 18:40: Theorem A (`r = 2`, regular target) via Lemma 5E + Hilbert hotel.
* 18:45: #1218 and #1219 re-checked (open). Background literature check on EHMR84 contents
  started.
