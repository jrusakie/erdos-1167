# Erdős Problem #1167 (negative stepping-up lemma): research log

Rigorous statements and proofs are in [`proof.md`](proof.md). This file is the log:
status checks, sources, the landscape, the routes tried and why each one stops, and the
reviews.

## 0. Problem

Let `2 ≤ r < ω`, let `λ` be an infinite cardinal, `γ ≥ 2`, and let `κ_α > r` (`α < γ`)
be cardinals. Does `2^λ → (κ_α+1)^{r+1}_{α<γ}` imply `λ → (κ_α)^r_{α<γ}`?
Here `+` is cardinal addition, so `κ+1 = κ` for infinite `κ`.

This is the formal statement `erdos_1167` in Formal Conjectures (`γ ≥ 2`, `κ α > r`).
Contrapositive form, used throughout:

> **NSU(λ, r, κ̄):** if `λ ↛ (κ_α)^r_{α<γ}`, then `2^λ ↛ (κ_α+1)^{r+1}_{α<γ}`.

Sources: erdosproblems.com/1167; [ErHa71, p. 20, Problem 2]; [EHMR84]; [EHR65, §§ 5, 13];
Komjáth, *The Erdős–Hajnal problem list*, BSL 2025 (paywalled, not read).

## 1. Status checks

| Date | Where | Result |
|---|---|---|
| 2026-12-21 | erdosproblems.com/1167 | Open. Last edited 2026-09-01. 0 proof claims, 3 archived comments (Zeraoulia ×2, Bloom), comments suspended. No "Recent developments". |
| 2026-12-21 | erdosproblemaday.com/submissions | 746 received, 200 published, none for #1167. `/report/1167` returns 404. |
| 2026-12-21 | mathmining.xyz | Leaderboard reads erdosproblemaday verdicts. No entry for #1167 seen (per-problem data is loaded by script). |
| 2026-12-21 | GitHub | Only stubs/templates. `mathdb-lean/problems` has E1167 challenge stubs, `lean4human` has a template, `rjwalters/lean-genius` has empty notes, the plasma-ai wiki lists it as open. `bjrtx/ordinal-step-up` covers ordinal stepping-up only. `mnn31/erdos-lean` proves only the finite-target variant. |
| 2026-12-21 | erdosproblems.com/1218, /1219 | #1218 (corrected statement, target `ℵ_{ω_{ω+1}}`) is open. Its one proof claim addressed an earlier mis-transcribed statement (comment by E. Li, 2026-09-03). #1219: Shelah proved the `(ℵ_ω)^2` question; Hajnal's 3-dimensional conjecture `2^{<ℵ_ω} → (ℵ_ω,4)^3` is recorded as open (citing Komjáth 2025). |
| 2026-12-21 | Formal Conjectures PRs | #1167: PRs 3791 (statement), 4187, 5492, 7216 (`finite_targets` marked solved). Nothing else. #1218: PR 8492 merged; 9792 links Palomar for the `same_first_target` variant; 9592 open. |
| 2026-12-21 | Palomar registry (`recent.json`, 200 entries) | No entry for #1167. |
| 2026-12-21 | lefttosolve.com, `lefttosolve2/open-math-agents` (71,044 files) | No #1167 files or claims. |
| 2026-12-21 | arXiv math.LO ("negative stepping-up", "stepping down", "Erdős 1167") | Only old papers. Related, not overlapping: arXiv 2502.16625 (Garti–Hayut–Shelah 2025, consistency of `λ^+ ↛ (λ^+,(3)_θ)^2` above a strong limit). |
| 2026-12-21 | JSP catalog | Not identified. Palomar abstracts mention IDs such as "JSP-000842"; no public catalog entry for #1167 found. |

## 2. Landscape and novelty checks

### 2.1 What was known

[EHMR84, Lemma 24.1, p. 132] (quoted in proof.md (C4)) proves NSU when, in our notation:
* (a) two targets are infinite and one of them is regular;
* (b) `r ≥ 3` and some infinite target is regular;
* (c) `r ≥ 3` and two targets are infinite;
* (d) `r ≥ 4` and some target is infinite;
* (e) all targets are finite.

These are the five cases on erdosproblems.com/1167. They are EHR65 Lemmas 5A–5D plus the
finite case. In EHR65 and EHMR84 the exponent is our `r+1`.

Further relevant known results (all checked on the page images of the scans):
* EHR65 Theorem 13 (p. 128): under GCH, `a^+ ↛ (a,5)^4` for singular `a`.
* EHR65 Theorem 14 (p. 129): under GCH, `a^+ ↛ (a,(4)_c)^3` for singular `a`.
* EHMR84 Corollary 25.5 (p. 141): `2^{<κ} ↛ (κ,r+1)^r` for `r ≥ 4` when `κ ↛ (κ)^2_2`.
* EHMR84 Theorem 25.6 / Corollary 25.7 (pp. 142–144): `2^κ ↛ (κ,(4)_ρ)^3` when
  `2^ρ ≥ cf κ` ("pseudo negative stepping-up").
* EHMR84 Theorem 20.2 (p. 110): if `κ` is singular and `2^κ = κ^+`, then
  `κ^+ ↛ (κ^+,(3)_{cf κ})^2` (bipartite form).

[ErHa71, p. 20] (Problem 2) says that the hardest case is `r = 2`, one singular target and
all others finite: "we cannot prove the statement even assuming G.C.H. (see Problem 1)".
Problem 1 there is erdosproblems #1218.

### 2.2 How novelty was checked

* EHR65: read §5 (Lemmas 5A–5F), §13 (13.1–13.14), Theorems 10–14 on the page images.
* ErHa71: Problems 1–3 (p. 20) on the page image.
* EHMR84: the full scan from the MTA library (REAL-EOD 15973, 350 pages).
  - Read on the page images: pp. 110, 132, 138–145, 245, 246, 251.
  - Read in the OCR text layer: pp. 133–137 (rest of §24, Lemma 24.2) and 247–253 (§40,
    Lemma 40.5, Problem 40.6).
  - We searched the whole OCR text layer for relations with superscript 4 and target 5
    (`(κ,5)^4`, `(κ, r+1)^r`). The only hits are Cor. 25.5 (base `2^{<κ}`), p. 142 (its
    proof) and §40 (Problem 40.6 and the list after it).
* Komjáth 2025 is closed access and was not read. Its content on #1167/#1218/#1219 is known
  only through erdosproblems.com.
* Online: erdosproblems (pages and forum), Formal Conjectures, Palomar, lefttosolve,
  GitHub, arXiv (table in §1).

## 3. Findings

### 3.1 Literal reading (size obstruction): settled, classical

With `γ ≥ 2` and all `κ_α > r`, if some `κ_α > λ` then the hypothesis
`2^λ → (κ_α+1)^{r+1}` is false, by EHR65 Thm 11: `2^λ ↛ (λ^+, r+2)^{r+1}`. So the
implication holds vacuously, and only `κ_α ≤ λ` matters. Zeraoulia's forum remark that the
hypothesis "might still hold non-vacuously" is wrong in this setting; Bloom's comment is
right. This is classical and claimed as nothing new. See proof.md, Prop. 1.

### 3.2 A complete solution contains three problems open since 1984 (no emerald)

proof.md Prop. 16 shows that a positive answer to #1167 implies:
* (a) EHMR84 Problem 25.8 = erdosproblems #1218 (GCH,
  `ℵ_{β+1} ↛ (ℵ_β,(4)_{ℵ_0})^3` for `β = ω_{ω+1}`). This link was already known: ErHa71
  p. 20 and EHMR84 p. 144 ("Lemma 24.1 is not applicable here to deduce (14)").
* (b) EHMR84 Problem 40.4 (p. 245): `2^{2^{<ℵ_{ω_1}}} ↛ (ℵ_{ω_1},ℵ_{ω_1})^3`. The
  premise `2^{<ℵ_{ω_1}} ↛ (ℵ_{ω_1},ℵ_{ω_1})^2` holds in ZFC (proof in Prop. 16).
* (c) EHMR84 Problem 40.6(ii) (p. 251): `2^{2^{<ℵ_{ω_1}}} ↛ (ℵ_{ω_1},5)^4`. EHMR84 itself
  states the premise `2^{<ℵ_{ω_1}} ↛ (ℵ_{ω_1},4)^3` and says that (17) "remains an open
  problem despite" it.

We found no solution of any of these after 1984. A negative answer would need a model of a
positive relation of the same kind, e.g. `2^{2^{<κ}} → (κ,5)^4`. We know of no method for
building such models (§4.4).

Conclusion: a complete solution means settling at least three problems open for 40 years,
one of them (#1218) going back to 1965. Following the instructions, the routes in §4 were
tried and documented before moving to partial results.

### 3.3 Partial results (proved in proof.md)

Novelty labels are as in proof.md: *known*, *easy* (a short combination of known results)
or *new*.

* **`r = 3`: everything except (★)** (proof.md Theorem 9).
  - (★): exactly one infinite target `κ`, singular and not a strong limit; finitely many
    colours; `λ = 2^{<κ} > κ` with `2^{<κ}` not attained.
  - New ingredient, Theorem 6: in ZFC, `2^κ ↛ (κ,5)^4` for every singular `κ`. This is
    EHR65 Theorem 13 without GCH. Same colouring; GCH was used only to bound a set of size
    `a` by `2^{a_ϱ} = a_ϱ^+ < a`, and we replace this by the classical fact that a
    lexicographically well-ordered subset of `2^D` has size `≤ |D|` (proof.md Lemma 3).
  - Other ingredients: the Erdős–Rado ramification bound `λ ≤ 2^{<κ}` (Lemma 8); EHR65
    Theorem 11 + Lemma 5B when `λ ≤ 2^ν` for some `ν < κ`; Lemma 5D + "Hilbert hotel"
    re-indexing when there are infinitely many finite colours.
  - Consequence: NSU holds for all `r ≥ 3` whenever every singular `κ` is a strong limit or
    has `2^{<κ}` attained, e.g. under GCH. (Under GCH everything needed is in EHR65.)
  - (★) is not vacuous (Prop. 10) and contains EHMR84 Problem 40.6(ii).
* **`r = 2`, exactly one infinite target, singular** (proof.md Theorem 13). This is
  ErHa71's "most difficult case".
  - New: the ramification bound `λ ≤ sup_{ν<κ} ν^μ` (Lemma 11) reduces every `λ` to
    `λ ≤ 2^μ` (EHMR84 relation (11), p. 142) or `λ = κ` (EHMR84 Cor. 25.7).
  - Consequences, all in ZFC unless stated:
    - `κ = ℵ_ω` with countably many finite colours;
    - every strong limit `κ` with `cf κ ≤ 2^μ`;
    - under GCH, `cf κ ≤ μ^+` (this also follows from EHR65 Thm 14).
  - Our block-product proof of `2^κ ↛ (κ,(4)_μ)^3` (Theorem 12) turned out to be EHMR84
    Cor. 25.7; it is credited as known.
* **`r = 2`, exactly one infinite target, regular** (Theorem 5). Easy: EHR65 Lemma 5E +
  Hilbert hotel; with finitely many finite colours the hypothesis fails
  (Erdős–Dushnik–Miller + Ramsey). It is not among the five listed cases.
* **`r = 2`, several singular targets** (Prop. 14). Small additions: `λ ≤ 2^ν` with
  `ν <` the least target, infinitely many finite colours with `λ ≤ 2^{|F|}`, or `λ` equal to
  one target and `(cf λ)^+ ≤` another.

## 4. Routes towards a complete solution and where each stops

### 4.1 EHR-style stepping-up for a singular target

The idea is to colour triples by `f` on the two δ-levels, by the δ-orientation `P_t`, and by
the η-pattern.
* Regularity enters only through EHR 13.8: a `K_{tt}` set of regular size `b` contains a
  `P_0` set of size `b`.
* For singular `κ`, "comb" sets defeat the obvious colourings. A comb is a spine of length
  `cf κ` with subtrees of sizes cofinal in `κ` hanging off it. Its comparable splitting pairs
  see only a union of small `f`-0-homogeneous sets.
* proof.md Prop. 15 gives an explicit `f` witnessing `κ ↛ (κ,(3)_{cf κ})^2`, together with a
  0-homogeneous comb of size `κ` for the natural stepped-up colouring.
* With more structure (η-patterns, a well-order `≺`) the adversary still controls the
  `≺`-order and the free coordinates. This is heuristic and noted only as an obstruction.

### 4.2 Block products (proof.md Theorem 12 = EHMR84 Cor. 25.7)

* What works: split coordinates into `cf κ` blocks of size `< κ` and colour inside blocks
  with Thm 11 colourings. Cross-block triples need a triangle-free colouring of `[cf κ]^2`
  with `μ` colours, so this needs `cf κ ≤ 2^μ`.
* Where it stops: if `θ = cf κ > 2^μ` (as in #1218), every cross-block colouring
  `g : [θ]^2 → {0} ∪ μ` with no non-zero monochromatic triangle must use the colour 0.
  Moreover, the vertices whose 0-neighbourhood is unbounded in `θ` form an unbounded set.
  - Otherwise, above some `β*`, every 0-neighbourhood is bounded. A recursion of length `θ`
    (θ regular) then builds a set of size `θ` with no 0-edge, on which `g` is a
    triangle-free `μ`-colouring. That forces `θ ≤ 2^μ`, a contradiction.
  - Such vertices are exactly the spine points that make combs (Prop. 15) come back.
* EHMR84 p. 144 asks whether `2^ρ ≥ cf κ` can be weakened to
  `cf κ ↛ (cf κ,(3)_ρ)^2`. This is the same obstacle.

### 4.3 Node-dependent cross-block colourings

The idea is to let the colour of a comparable pair `s ⊊ s'` depend on the node `s`, not only
on its level.
* Needed: a colouring of comparable node pairs with no non-zero monochromatic chain triangle,
  such that every 0-homogeneous wide tree is small.
* Every attempt found reduces to a uniform bound on combs that conflicts with
  `(2^μ)^+ → (μ^+)^2_μ`. No construction found.

### 4.4 Consistency of a counterexample

* Under GCH, EHR's Theorem I decides `λ → (b)^r` outside condition (6), so a GCH
  counterexample must be a (6)-case. That would refute the EHR conjecture, i.e. give a
  positive answer to the #1218-type relation `ℵ_{β+1} → (ℵ_β,(4)_{ℵ_0})^3`.
* Without GCH, the ramification bounds (proof.md Lemmas 8, 11) force a counterexample right
  at the Erdős–Rado threshold: `λ ≤ 2^{<κ}` (`r = 3`) or `λ ≤ sup_{ν<κ}ν^μ` (`r = 2`).
* We know of no forcing technique for positive relations of this kind at singular targets.

### 4.5 The (★) gap for `r = 3`

* Theorem 6's colouring with the coordinates `2^{<κ}` cut into blocks of size `2^{τ_i}`
  fails: tails inside one block are only bounded by `2^{τ_i}`, which can exceed `κ`.
  Lemma 3 does not help there, because the coordinates of one block are no longer an
  initial segment of size `< κ`.
* Adding inside-block 5B-colourings creates 1-homogeneous 5-sets of block pattern
  `(i,i,i,j)`.
* Using the hypothesis colouring `f` on cross-block δ-triples loses one in the target:
  5-sets with δ-pattern `d_0 > d_1 < d_2 < d_3` are not caught.
* Inside-block bounds at regular `τ_i^+` hold but do not add up to less than `κ`.
* EHMR84 p. 251 explains the same failure in its own terms: `⟨ℵ_{ω_1},5⟩` satisfies its
  condition (39.8), so its Lemma 40.1 does not apply.
* Settling (★) seems to need either Hajnal's conjecture (#1219) or a new construction.

**Decision (2026-12-21).** Routes 4.1–4.5 are stuck. Each one needs either a solution of
one of the three open problems in §3.2 or a new technique for positive relations. Per the
instructions, the partial results (rubies) are written up as separate submissions.

## 5. Reviews

### 5.1 Independent review 1 (subagent; given only the proof text)

Verdict: no false results; all proofs hold in ZFC. It checked the citations (C1), (C5)–(C8)
against the EHR65 scan (pp. 118–127), including that 13.7 holds for singular `b`.

Findings, and what was done:
* **Major.** The case "≥ 2 infinite targets, all singular, `r = 3`" relied on EHMR84 24.1(c),
  then cited only through the erdosproblems summary. *Fixed:* Lemma 24.1 is now quoted from
  the scan (p. 132). We also give an independent proof (proof.md Prop. 7).
* **Minor.**
  - Missing cases (`λ = κ`; `κ ≤ μ^+`; `r = 2` with no infinite target) and an overstated
    table. *Fixed:* Theorem 13 cases 4–5, new table.
  - Novelty labels on easy combinations. *Fixed:* labels are now known / easy / new.
  - Clashes in notation (`λ`, `κ_i`, `F`). *Fixed:* `ℓ`, `τ_i`, `χ`.
  - Details in the comb proposition and in (C8). *Fixed.*
  - A simpler Case 2 in Theorem 6. *Adopted.*

### 5.2 Citation corrections found while re-checking sources

* `ℵ_{ω+1} ↛ (ℵ_{ω+1},(3)_{ℵ_0})^2` under GCH had been attributed to EHR65 Theorem 10.
  That theorem assumes `cf > ℵ_0`. Now cited as EHMR84 Theorem 20.2 (p. 110) and relation
  (15) on p. 144.
* Our "Theorem C" block product is EHMR84 Cor. 25.7. It is now credited as known.
* The premises of Problems 40.4/40.6(ii) and the statement "(★) is not vacuous" are
  essentially in EHMR84 §40. Now credited.

## 6. Log (2026-12-21)

* Status checks (table in §1); sources downloaded (EHR65, ErHa71, ErHa74, Erdős–Rado 1956,
  de Graaf thesis). Komjáth 2025 is paywalled.
* Size obstruction settled via EHR65 Thm 11 (classical); reduction to `κ_α ≤ λ`.
* Read EHR65 §13–14 in full (13.1–13.14, Lemmas 5A–5F, Thms 11–14); 13.8 is the regularity
  bottleneck.
* Comb obstruction for the `f`-based colourings (§4.1).
* Block product for `r = 2`; ramification bound for `r = 2`; `κ = ℵ_ω` settled.
* `r = 3`: Lemma 5D + Hilbert hotel; ramification `λ ≤ 2^{<κ}`; Thm 11 + 5B; EHR65
  Theorem 13 made ZFC (Lemma 3). Gap (★) located; linked to #1219.
* `r = 2`, regular target, via Lemma 5E + Hilbert hotel.
* First commit; independent review 1 launched; literature agent launched.
* EHMR84 scan found and downloaded (MTA REAL-EOD). Lemma 24.1, §25, §40 and Theorem 20.2
  read on the page images. Block product identified as Cor. 25.7. Problems 40.4 and
  40.6(ii) identified as instances of #1167.
* Online novelty checks (Formal Conjectures, Palomar, lefttosolve, arXiv, JSP).
* proof.md rewritten: review fixes, exact citations with quotes, Prop. 7 (independent proof
  of 24.1(c) for exponent 4), Props. 10, 14, 16, renumbering.
