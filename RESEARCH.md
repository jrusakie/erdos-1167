# Erdős Problem #1167 (negative stepping-up lemma): research log

This file is the log: status checks, sources, the landscape, the routes tried and why each one
stops, and the reviews. The statements and proofs are in these files:
* [`proof.md`](proof.md): the main result (#1167 is independent of ZFC, if supercompact
  cardinals are consistent) and the list of all steps;
* [`counterexample.md`](counterexample.md) and [`positive.md`](positive.md): its two halves;
* [`zfc-results.md`](zfc-results.md): what we can prove in ZFC. Until 2026-12-22 this file was
  called `proof.md`, and the reviews 1–3 use the old name.

The order of events: on 2026-12-21 (Claude Opus 5.5) we found the partial results in ZFC and did
not see a way to the full problem. In the night to 2026-12-22 (Claude Opus 5.6) we found the
counterexample (§4.7) and the positive side (§4.8).

## 0. Problem

Let `2 ≤ r < ω`, let `λ` be an infinite cardinal, `γ ≥ 2`, and let `κ_α > r` (`α < γ`)
be cardinals. Does `2^λ → (κ_α+1)^{r+1}_{α<γ}` imply `λ → (κ_α)^r_{α<γ}`?
Here `+` is cardinal addition, so `κ+1 = κ` for infinite `κ`.

This is the formal statement `erdos_1167` in Formal Conjectures (`γ ≥ 2`, `κ α > r`).
Contrapositive form, used throughout:

> **NSU(λ, r, κ̄):** if `λ ↛ (κ_α)^r_{α<γ}`, then `2^λ ↛ (κ_α+1)^{r+1}_{α<γ}`.

Sources: erdosproblems.com/1167; [ErHa71, p. 20, Problem 2]; [EHMR84]; [EHR65, §§ 5, 13];
Komjáth, *The Erdős–Hajnal problem list*, BSL 2025, Problem 2 (read in the author's copy).

In EHMR84 (Definition 38.1 a), p. 234) "NSU for every `λ`" is the property `ns(r+1, κ̄+1)`.
Chapter IX (§§ 38–41) studies it systematically. Theorem 41.1 (pp. 253–256) summarises what
the book knows, with two exceptional configurations that lead to its Problems 40.4 and 40.6.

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
| 2026-12-21 | GitHub `1337isnot1337/solved-conjectures` issue #1091 | A "working reservation" on #1167, opened 2026-11-27, with no update since. It claims "palette"-type partial results: `r ≥ 3` with infinite palettes, and `r = 2` with infinite upper tails. It says *"The singular one-infinite-target pair case remains open here."* The same account holds #1218 (issue #1153) and #1168 (issue #1146). Nothing about Problems 40.4/40.6 or ordered sets. |
| 2026-12-21 (evening) | erdosproblems.com `robots.txt` | It disallows AI agents, `Claude-User` included, and erdosproblemaday says the site asked AI agents not to read it on 2026-11-19. From this check on we no longer fetch erdosproblems.com. The final look at /1167 is left to Juan (COMPROBACIONES.md §1). The earlier rows of this table were read before we noticed this. |
| 2026-12-21 (evening) | erdosproblemaday.com/problem/1167 | "OPEN", database updated 2026-01-23; "Nobody has sent us an attempt yet". |
| 2026-12-21 (evening) | erdosproblemaday.com/submissions | 779 received, 200 published, none for #1167. DotCSV (OpenAI Codex) has published partial submissions on #1218 (`wzv9xk`: #1218 under GCH plus a square principle; verdict PARTIAL) and #1168 (`6dts3p`, PARTIAL). |
| 2026-12-21 (evening) | GitHub `dotcsv/ErdosProblems` | Folders 1094, 1168, 1170, 1175, 1192, 1210, 1218 and others; no 1167. Last push 2026-12-21 17:34 UTC. DotCSV works on neighbouring problems, so this folder is worth checking again. |
| 2026-12-21 (evening) | `teorth/erdosproblems` (`data/problems.yaml`) | #1167: open, last update 2026-01-23. #1218: open. #1219: "proved (Lean)", via Shelah's 1975 theorem; its question is the pair relation `2^{<ℵ_ω} → (ℵ_ω)^2`, not Hajnal's conjecture. |
| 2026-12-21 (evening) | mathmining.xyz (page code) | `gemOf`: a submission with verdict VERIFIED or PARTIAL is a ruby unless it settles the problem (emerald) or is an exposition. Rubies of one miner on one problem are worth 2, 1, 1, then 0.5 and 0.3; UNVERIFIED and REFUTED give nothing. |
| 2026-12-21 (evening) | arXiv API (math.LO: "stepping up", "negative partition", "partition relation" + singular, "ordered set" + "partition relation") | New since the morning: Todorcevic–Zhang, *Stepping up to higher dimensions*, arXiv 2611.35292 (2026-11-25): strong colourings `[ω_3]^4 → ω` via walks. Different setting (strong colourings at `ω_3`, no singular cardinals, no ordered sets); no overlap. |
| 2026-12-21 (night) | GitHub `1337isnot1337/solved-conjectures` issues #1146 (#1168) and #1153 (#1218) | Read after review 3 cited them. Both reservations were released on 2026-12-14 with the problems unresolved. #1153 studies tree colourings for #1218 and reduces it to an open condition (Z) on a pair colouring. Neither issue is about #1167 itself, ordered sets or Problems 40.4/40.6. |
| 2026-12-22 | erdosproblemaday.com/submissions | Same page as the evening before; none for #1167. |
| 2026-12-22 | Zenodo (search "Erdős 1167") | Three preprints by Yi Yu, all of 2026-12-01 and all with positive cases in ZFC: records [24715695](https://zenodo.org/records/24715695), [24731188](https://zenodo.org/records/24731188) and [24731328](https://zenodo.org/records/24731328). Read in full; each says that the full problem remains open. They do not touch the parameters of the counterexample, and all their cases with infinite `λ` are in EHMR84 (§2.3). |
| 2026-12-22 | hexagonmath.org, 2612.00709v1 (C. Xiang, 2026-12-07) | Independence results formalised in Lean for #1127, #623 and #474. Not #1167. |
| 2026-12-22 | GitHub `lean4human/L4H-20261217-003548-C547-CardinalPartitionNegativeSteppingUp` (2026-12-17) | Named by review 7. It only contains the statement of #1167 and an empty proof template. No proof or disproof. |
| 2026-12-22 | GitHub (repositories, issues, pull requests, code, commits) | Nothing new about #1167. Issue #1091 of `1337isnot1337/solved-conjectures` is unchanged since 2026-11-27. |
| 2026-12-22 (last look before publishing) | erdosproblemaday.com (`/problem/1167`, `/submissions`, `/report/1167`), mathmining.xyz, `dotcsv/ErdosProblems`, Formal Conjectures, `teorth/erdosproblems`, Palomar (`recent.json`, 200 entries up to 2026-12-21), lefttosolve.com, GitHub code search | 838 received, 200 published, none for #1167; "Nobody has sent us an attempt yet". No folder, entry, pull request or claim that settles #1167. The plasma-ai wiki has a rejected claim (R. Zeraoulia, 2026-01-31): the one-colour counterexample to the literal wording, which §3 already covers. `grandchallenge/MATH-PROGRAMME`, `Aperturesurvivor/SolveEveryProblem` and `proofbee` only list the problem as open. The erdosproblems.com page is left to Juan (COMPROBACIONES.md §1). |
| 2026-12-21 | Komjáth 2025 (Cambridge page) | Only the abstract and reference list are open; the reference list cites EHMR84. The list covers the Erdős–Hajnal problem lists, not the problems of the EHMR84 book. |
| 2026-12-22 | Komjáth 2025 ([author's copy](https://kope.web.elte.hu/html/p78.pdf), dated 2024-09-18, linked from his list of papers) | Read: Problems 1–5 and 14–19. #1167 is Problem 2. The survey lists the five known cases of EHMR84, Lemma 24.1, and nothing else; no consistency result is mentioned. |

## 2. Landscape and novelty checks

### 2.1 What was known

[EHMR84, Lemma 24.1, p. 132] (quoted in zfc-results.md (C4)) proves NSU when, in our notation:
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
* EHMR84 Corollary 25.9 (p. 145): `2^{2^{<κ}} ↛ (κ,κ,(4)_ρ)^3` when `2^ρ ≥ cf κ` and
  `2^σ < 2^{<κ}` for all `σ < κ`. This is the closest antecedent of Theorem C(i): it has `ρ`
  extra colours of target 4. Just below, the book notes that Lemma 24.1 *"is not applicable
  here"* for `ℵ_{ω_1}` (found by review 3, M2).
* EHMR84 Corollary 17.6 (p. 98), relation (24): `(λ^{<ρ})^+ → (λ^{<ρ},(ρ)_{τ_1},(σ)_{τ_2})^2`.
  It contains zfc-results.md Lemma 11A, as does Hajnal–Larson 2010, Theorem 2.9 (review 3, M3).
* EHMR84 Theorem 35.4 b)(ii) (p. 222): the book's sufficient condition for positive `r = 2`
  relations whose largest target is below the base. It contains zfc-results.md Lemma 11 (checked
  on 2026-12-21, night), so Theorem 13 is an easy combination of known results.
* EHMR84 §37 (pp. 229–232, *Sierpiński partitions*): the relation `κ →^S (ρ,σ)^2`
  (Definition 37.2) is the negation of the hypothesis of Theorem A. The section treats
  pairs only.

[ErHa71, p. 20] (Problem 2) says that the hardest case is `r = 2`, one singular target and
all others finite: "we cannot prove the statement even assuming G.C.H. (see Problem 1)".
Problem 1 there is erdosproblems #1218.

EHMR84 Chapter IX (read after review 2; quotes in zfc-results.md §0) goes much further than the
five listed cases:
* Lemma 39.3 (pp. 242–243): NSU holds for `r = 3` except when there is exactly one infinite
  target, which is singular, and finitely many colours (its exception (8)). For `r = 2` it
  holds except in its exception (9).
* Lemmas 40.2, 40.3, 40.5, 40.7 (pp. 244–252) settle most of exception (8) for specific
  `λ`.
* Theorem 41.1 (pp. 253–256): "(Exception 1)" leads to Problem 40.4 and "(Exception 2)" to
  Problem 40.6.
* For `r = 3` (our numbering), what the book leaves open is (★★) of zfc-results.md Theorem 9
  without the condition on `cf κ`. Review 2 pointed this out (§5.3).
* Relations "established by an ordered set" (Definition 19.5, p. 107; Sierpiński
  partitions) and their ordered sums (Theorem 21.1, pp. 114–115) are standard tools in the
  book. The book has no stepping-up lemma for them. Our Theorem A is such a lemma.

### 2.2 How novelty was checked

* EHR65: read §5 (Lemmas 5A–5F), §13 (13.1–13.14), Theorems 10–14 on the page images.
* ErHa71: Problems 1–3 (p. 20) on the page image.
* EHMR84: the full scan from the MTA library (REAL-EOD 15973, 350 pages).
  - Read on the page images by me: pp. 109 (Corollary 19.8), 110, 115 (Corollaries
    21.2–21.3), 117 (Corollary 21.5 and Shelah's theorem), 132, 138–145 (§§ 24–25),
    172 (Theorem 29.6), 245, 246, 249 (Lemma 40.5), 251 (Problem 40.6, Lemma 40.7),
    253–254 (Theorem 41.1, conditions and Exception 1).
  - Read on the page images by review 2 (renders kept in `sources/img/review2/`): pp.
    105–118, 122, 141–142, 158–159, 215–245, among them Definition 38.1 (p. 234), Lemma
    39.3 (pp. 242–243) and Lemma 40.2 (p. 244).
  - Read in the OCR text layer: §§ 19–22 (pp. 105–120), pp. 133–137 (rest of §24, Lemma
    24.2), §35 (pp. 215–224: Lemmas 35.2–35.3, Theorem 35.4 and its proof), §§ 38–41
    (pp. 233–260), Section 7 (p. 45, the logarithm `L_λ(κ)`), and the parts of Chapter V
    on ordered sets.
  - Read on the page images after review 3 (its renders, kept in `sources/review3/img/`):
    pp. 98 (Corollary 17.6), 141 (Corollary 25.4), 145 (Corollary 25.9), 229 (§37,
    Definition 37.2), and Hajnal–Larson 2010, p. 12 (Theorems 2.9 and 2.11).
  - Searches of the whole OCR text layer: relations with superscript 4 and target 5; every
    occurrence of "ordered set" and "established by". They occur on pp. 105–116 and 175
    (Chapter V), on pp. 229–230 (§37, Sierpiński partitions, pairs only) and in unrelated
    places (Specker types on pp. 326–327, the bibliography and the index); none in §§ 24–25
    or Chapter IX. An earlier version of this line missed §37; review 3 found it.
* Review 3 (§5.4) read on the page images §§ 16–17, 19, 21, 23–25, 29, 37, 38–41 and
  51–53 of EHMR84 and Hajnal–Larson 2010, and ran 7 web searches (negative stepping-up for
  ordered sets or singular cardinals, "Problem 40.4/40.6", Sierpiński partitions,
  "established by an ordered set", `2^{2^{<κ}}` with `(κ,κ)^3`). It found no earlier
  source for Theorem A, for Theorem C in its new region or for Corollary D.
* Novelty of Theorem A and Corollary D (2026-12-21):
  - EHMR84 lists Problems 40.4 and 40.6(ii) as open. Lemma 40.7 solves only a weaker
    weak-power version. Hajnal–Larson, *Partition relations* (Handbook of Set Theory, 2010)
    mentions only Problem 25.8 from these pages.
  - Web searches found no later solution and no stepping-up lemma for ordered sets. Queries
    included "Problem 40.4", "Problem 40.6", negative stepping-up for singular cardinals,
    Sierpiński partition stepping up, and Komjáth's list.
  - Closest work found: Eisworth, *Getting more colors* (arXiv 0912.5366): square-bracket
    relations at successors of singular cardinals, a different question. Garti–Hayut–Shelah
    (arXiv 2502.16625): consistency results for pairs.
  - No erdosproblems.com entry corresponds to Problems 40.4 or 40.6 (Formal Conjectures
    files 1128, 1168, 1169, 1171, 1173 checked; #1168 is the `ℵ_{ω+1}` pair problem).
* Komjáth 2025 is closed access at the publisher. On 2026-12-22 we found the author's copy and read the
  relevant parts (§2.3).
* Online: erdosproblems (pages and forum), Formal Conjectures, Palomar, lefttosolve,
  GitHub, arXiv (table in §1).

### 2.3 Novelty of the independence result (2026-12-21 and 22)

We looked for a consistent failure of the negative stepping-up lemma, for a consistency result about
triples at a singular cardinal, and for any claim about #1167.
* EHMR84, p. 144: the authors do not know whether the condition in Corollary 25.7 can be weakened. Our
  model answers this (consistently, in the negative).
* Hajnal–Larson, *Partition relations* (Handbook of Set Theory, 2010), §2.3: states the Negative
  Stepping-up Lemma with the known restrictions (Theorem 2.11) and quotes Problem 25.8 as open. It
  reports that Shelah and Stanley proved that `λ → (λ,ω_1)²` can be true and can be false for singular
  `λ` that are not strong limits; these results are about pairs.
* Shelah–Stanley, *A theorem and some consistency results in partition calculus* (1987): introduction
  read; Theorems 1–6 are about pairs.
* Shelah–Stanley, *More consistency results in partition calculus* (Israel J. Math. 81 (1993) 97–110): read in
  full after the reviews, in the published version kept in Shelah's archive
  ([Sh:293](https://shelah.logic.at/papers/293/)). It proves Theorem 6 of the 1987 paper
  (`ℵ_{c^+} → (ℵ_{c^+},ℵ_1)²` with `ℵ_{c^+}` not a strong limit) through a canonization property, and an
  ordinal relation in §3. All its relations are about pairs. It says nothing about triples, about `2^λ` or
  about the stepping-up lemma.
* Other papers in the same archive, searched for singular cardinals and exponent 3:
  [Sh:419](https://shelah.logic.at/papers/419/) (Cohen sets and `λ → (λ,ω+1)²`),
  [Sh:761](https://shelah.logic.at/papers/761/) and [Sh:881](https://shelah.logic.at/papers/881/) are about pairs.
  [Sh:288](https://shelah.logic.at/papers/288/) and [Sh:289](https://shelah.logic.at/papers/289/) treat
  `n`-tuples, but not at singular cardinals. No overlap with Theorem A.
* arXiv: Garti–Hayut–Shelah 2502.16625 (pairs), Shelah 2601.02923 (pairs), Todorcevic–Zhang 2611.35292
  (strong colourings at `ω_3`). Web searches for "negative stepping up" with "consistent",
  "supercompact", "Magidor forcing", "Prikry" found nothing else.
* Dobrinen–Shelah, *The Halpern–Läuchli theorem at singular cardinals and failures of weak versions*
  (arXiv 2209.11226; introduction and §4 read, §3 only its statements). It is an antecedent of the
  method: Cohen subsets, then a Prikry sequence. It is about trees and countable cofinality and has no
  partition relation for triples. Its Theorem 1.7(3) (a weak form of the theorem fails if `cf κ` is the
  successor of a regular cardinal) fits our picture: our `cf λ` is the successor of a singular cardinal.
* GitHub, Formal Conjectures (issue #6591 and PR #7216 on #1167), Palomar, lefttosolve, the plasma-ai
  wiki: no claim about #1167.
* Yi Yu, three preprints on Zenodo (2026-12-01), produced by AI models. We compared every case with ours:
  - 24731188 treats `r = 2`, `γ` infinite and a distinguished infinite target `χ`, in three cases: (1) `χ`
    regular and the other targets finite (EHMR84 Lemma 39.3, Case 2); (2) `λ < χ` (classical);
    (3) `λ = χ` singular with `cf χ ≤ 2^γ` (EHMR84 Cor. 25.7). The counterexample has `λ = χ` singular,
    `γ = ω` and `cf λ > 2^ω`. This is exactly the complement of case (3), so there is no conflict.
  - 24731328 treats `r = 3` with two infinite targets and `r ≥ 4` with one (EHMR84 Lemma 24.1 c), d)), and
    adds a bound for finite `λ`, which is outside the problem as we state it.
  - 24715695 treats `r ≥ 3` with `γ` infinite, or with an infinite target `χ → (χ,5)^4`
    (EHMR84 Lemmas 24.1 and 39.3).
  - None of them contains Theorem A or C of `zfc-results.md`, and none speaks about consistency.
* Komjáth, *The Erdős–Hajnal problem list* (Bull. Symb. Logic 31 (2025) 418–461), author's copy. Problem 2 is
  #1167. Of it the survey says only that EHMR84 "reports on the following special cases already proved" and
  gives the five cases of Lemma 24.1. Under Problem 4 it describes the results of Shelah and Stanley (1987
  and 1993): both are about the pair relation `ℵ_{c^+} → (ℵ_{c^+},ℵ_1)²`.
* **The sister question for square brackets** (found by review 7). Problem 17 of the 1971 list (p. 25) asks
  the question of #1167 for `λ ↛ [κ_α]^r`. Erdős and Hajnal, *Unsolved and solved problems in set theory*
  (1974; [scan](https://users.renyi.hu/~p_erdos/1974-36.pdf)), p. 274: *"A positive answer cannot be proved
  since e.g. assuming G.C.H. this would imply"* a relation *"which is independent"*; and *"It seems likely
  that a very general form of the stepping up lemma is true in L but we do not know if anyone has worked out
  the details yet."* So independence was known for the sister question, and something like our positive side
  was expected. It does not touch #1167: on p. 269 they say that the status of Problems 1–5, on the
  ordinary relation, *"did not change"*. Komjáth reports (Problem 17) that Todorcevic, *Aronszajn trees and
  partitions* (Israel J. Math. 52 (1985) 53–58), has a stepping-up lemma for square brackets under `□_λ`.
* Garti, *Quadruples and cubes* (arXiv 2609.11239): abstract read; polarized relations, a different subject.
* **Not read:** the full text of Todorcevic 1985 (we found no open copy). Its abstract says that a kind of
  `κ^+`-Aronszajn tree *"is used to construct some strong negative partition relations on"* `κ^+`. Theorem A
  needs a positive relation at `2^λ`, so it cannot be there. By title, none of the eight papers that OpenAlex
  lists as citing it is about a failure of the stepping-up lemma.

## 3. Findings

### 3.1 Literal reading (size obstruction): settled, classical

With `γ ≥ 2` and all `κ_α > r`, if some `κ_α > λ` then the hypothesis
`2^λ → (κ_α+1)^{r+1}` is false, by EHR65 Thm 11: `2^λ ↛ (λ^+, r+2)^{r+1}`. So the
implication holds vacuously, and only `κ_α ≤ λ` matters. Zeraoulia's forum remark that the
hypothesis "might still hold non-vacuously" is wrong in this setting; Bloom's comment is
right. This is classical and claimed as nothing new. See zfc-results.md, Prop. 1.

### 3.2 Why a complete solution looked out of reach on 2026-12-21

This section is the state of 2026-12-21. Two of its points still stand: a proof in ZFC would have
settled #1218, and a counterexample needs a model of a positive relation. The third one, that no
method for such models is known, was wrong: see §4.7.


* **Positive direction.** A positive answer to #1167 implies EHMR84 Problem 25.8 =
  erdosproblems #1218 (GCH, `ℵ_{β+1} ↛ (ℵ_β,(4)_{ℵ_0})^3` for `β = ω_{ω+1}`). This is
  zfc-results.md Prop. 16. The link was already known: ErHa71 p. 20 and EHMR84 p. 144 ("Lemma 24.1
  is not applicable here to deduce (14)"). #1218 is listed as open, and another account
  holds a reservation on it (§1).
* **`r = 3` with `cf κ = ω`.** Here #1167 is tied to EHMR84 Problem 40.6(i). The book asks
  whether `2^{<ℵ_ω} → (ℵ_ω,4)^3` or `2^{2^{<ℵ_ω}} → (ℵ_ω,5)^4`. If the first fails and the
  second holds, #1167 has a negative answer. The first is Hajnal's conjecture, open; it is
  recorded in a remark on the page of #1219, whose own question (the pair relation) Shelah
  proved.
* **Negative direction.** A negative answer needs a model of a positive relation of this
  kind. On 2026-12-21 we knew of no method for building such models (§4.4); §4.7 has one.
* Problems 40.4 and 40.6(ii), listed here before as further obstacles, are now solved by
  our Theorem A (zfc-results.md Corollary D).

Conclusion: a complete solution would settle #1218 (open since EHR65, 1965) and decide the
`cf κ = ω` case of Problem 40.6. The routes in §4 were tried and documented before moving to
partial results, as the instructions require.

### 3.3 Partial results (proved in zfc-results.md)

Novelty labels are as in zfc-results.md: *known*, *easy* (a short combination of known results)
or *new*.

* **New: order stepping-up** (zfc-results.md §2).
  - Theorem A: if a linear order of size `≥ λ` has no well-ordered subset of size `κ_0` and
    no conversely well-ordered subset of size `κ_1`, then `2^λ ↛ (κ_0,κ_1)^3`. No
    regularity is needed.
  - Theorem C: for singular `κ` with `cf κ ↛ (cf κ)^2_2` (e.g. `cf κ = ω_1`) and every
    `λ ≤ 2^{<κ}`: `2^λ ↛ (κ)^3_2` and `2^λ ↛ (κ,5)^4`. It is new only for
    `λ = 2^{<κ} > κ` with `2^{2^ν} < 2^{2^{<κ}}` for every `ν < κ` (review 3, M1); for the
    other `λ` both relations were known. The closest known result is EHMR84 Corollary 25.9,
    with extra colours.
  - Corollary D: EHMR84 Problems 40.4 and 40.6(ii), open since 1984, have positive answers
    in ZFC, without the book's extra hypotheses.
* **`r = 3`** (Theorem 9). NSU holds except in (★★): exactly one infinite target `κ`,
  singular with `cf κ = ω` or weakly compact; `γ = 2` with finite target 4; `λ = 2^{<κ} > κ`;
  `2^{2^ν} < 2^{2^{<κ}}` for every `ν < κ`.
  - The new step is step 8 (Theorem C). Everything else is known or easy (EHMR84 Lemmas
    39.3, 40.2, 40.5; Corollary 19.8 + Theorem 25.1). Steps 9–11 do not depend on `cf κ`,
    so what step 8 adds is the configuration of (★★) with `cf κ ↛ (cf κ)^2_2`.
  - Before Theorem C the open configuration contained every singular `κ`.
* **`r = 2`** (Corollary F, Theorem 13, Prop. 14).
  - New: two targets `≥ κ` with `κ` singular, `cf κ ↛ (cf κ)^2_2` and `λ = 2^{<κ} > κ`,
    `2^{2^ν} < 2^{2^{<κ}}` for every `ν < κ` (the smaller `λ` were known). With known
    results this settles the two-colour case where both targets equal the same singular
    `κ`, for every `λ`.
  - Theorem 13 (one singular target): an easy combination of known results. Its case 6 and
    (a), (b) rest on Lemma 11, which is a special case of EHMR84 Theorem 35.4 b)(ii)
    (checked on 2026-12-21, night). Not claimed; it is kept because it locates the open
    part. So there is no third independent partial result for a separate submission.
* **Retracted novelty claims** (review 2, §5.3): Theorem 6 (`2^κ ↛ (κ,5)^4` in ZFC) is
  EHMR84 Cor. 19.8 + Thm 25.1(4). Theorem 9 steps 7, 9–11 are in EHMR84 §40. Theorem 5,
  step 4 is in Lemma 39.3. Prop. 10 is Cor. 25.4(iii).

## 4. Routes towards a complete solution and where each stops

### 4.1 EHR-style stepping-up for a singular target

The idea is to colour triples by `f` on the two δ-levels, by the δ-orientation `P_t`, and by
the η-pattern.
* Regularity enters only through EHR 13.8: a `K_{tt}` set of regular size `b` contains a
  `P_0` set of size `b`.
* For singular `κ`, "comb" sets defeat the obvious colourings. A comb is a spine of length
  `cf κ` with subtrees of sizes cofinal in `κ` hanging off it. Its comparable splitting pairs
  see only a union of small `f`-0-homogeneous sets.
* zfc-results.md Prop. 15 gives an explicit `f` witnessing `κ ↛ (κ,(3)_{cf κ})^2`, together with a
  0-homogeneous comb of size `κ` for the natural stepped-up colouring.
* With more structure (η-patterns, a well-order `≺`) the adversary still controls the
  `≺`-order and the free coordinates. This is heuristic and noted only as an obstruction.

### 4.2 Block products (zfc-results.md Theorem 12 = EHMR84 Cor. 25.7)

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
* Without GCH, the ramification bounds (zfc-results.md Lemmas 8, 11) force a counterexample right
  at the Erdős–Rado threshold: `λ ≤ 2^{<κ}` (`r = 3`) or `λ ≤ sup_{ν<κ}ν^μ` (`r = 2`).
* On 2026-12-21 we knew of no forcing technique for positive relations of this kind at singular
  targets. The first point above explains where to look: the counterexample must live in a model
  without GCH, or refute the conjecture of EHR65. §4.7 does the former.

### 4.5 The (★) gap for `r = 3` (now narrowed: see §4.6)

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
* Settling (★) seems to need either Hajnal's conjecture (remark on #1219) or a new construction.

### 4.6 What worked: use the order, not the colouring

* For singular targets the obstacle in §4.1 is that a colouring `f` of pairs can be
  arbitrary. Then a comb's comparable splitting pairs see only `f`-0-pairs.
* The relevant pair colourings in EHMR84 Chapter IX (Corollary 21.5 (iii) for
  `2^{<κ} ↛ (κ,κ)^2`) are Sierpiński partitions of a linear order. The comparison
  "`ψ(first δ)` versus `ψ(second δ)`" can then be read along the in-order of the splitting
  tree, and that order is transitive.
* Combined with the `≺`-pattern (peaks and valleys), every homogeneous set yields a
  well-ordered or conversely well-ordered subset of the order of its own size (zfc-results.md
  Theorem A).
* Where it stops: for `cf κ = ω` or weakly compact there is no such order of size
  `2^{<κ}`, and Shelah's theorem even gives `2^{<κ} → (κ)^2_2` in the critical case.
  Problem 25.8 (#1218) asks for target `(4)_{ℵ_0}` instead of `κ` for the second colour,
  which a single linear order cannot give.

### 4.7 What worked for the full problem: a model without GCH

* *First attempt.* Take for `λ` a singular limit of supercompact cardinals; then `2^λ = λ^+`. Try to
  prove `λ^+ → (λ,(4)_ω)³` by reflection. This would refute the conjecture of EHR65, and by DotCSV's
  theorem it must use the failure of square principles. We did not finish it.
* *Second attempt.* Give up `2^λ = λ^+`. If `2^λ` is large because Cohen subsets of `λ` were added
  before `λ` was made singular, the points of `2^λ` are indiscernible to a high degree. Then
  approximations of a point `y` below `y` can be found by genericity instead of reflection.
* The colour of a triple in the extension by Magidor's forcing is decided by a pure condition up to
  a name in `V_λ`. This turns a colouring in the extension into `λ` many colourings in the ground
  model, one for each level of the generic club.
* The first versions used a measurable cardinal above `λ` and long sequences of approximations. Both
  turned out to be unnecessary: the Erdős–Rado theorem for 6-tuples gives enough homogeneity, and
  one ultrafilter for each limit point is enough.
* The difficulty was a circular definition. The ultrafilters are needed to define the functions
  `E(z;y)`, and the points must then be made homogeneous for these functions, which changes the
  ultrafilters. The Transfer lemma (`counterexample.md`, 4.4(b)) solves this: on the smaller set there
  are ultrafilters with the same limits.
* The same argument must not prove too much. If `cf λ ≤ 2^ω`, then `2^λ ↛ (λ,(4)_ω)³` by EHMR84
  Corollary 25.7; the proof does not apply, because 6.1 uses `(2^ω)^+ < cf λ`. If `2^λ = λ^+`, square
  principles refute the relation; the proof does not start, because it needs `2^λ ≥ ℶ_{16}(λ)^+`.
  Review 5 looked at this question with a program (`checks/review5/4_demasiado.py`).

### 4.8 The positive side

* Under GCH, all of EHR65 and EHMR84 leaves one type of relation open (Exception 3). We checked that
  #1167 under GCH is equivalent to the conjecture of EHR65 about this type (`positive.md`,
  Proposition 5), and gave a direct proof that does not need the long theorems of the book.
* DotCSV's manuscript on #1218 proves that conjecture from square principles, for all parameters. We
  read the proof, and wrote a shorter one for the full `□_κ`. So `V = L` implies the statement of
  #1167.

**Decision (2026-12-21, revised).** Routes 4.1–4.5 are stuck, and the full problem contains
#1218 (§3.2). Route 4.6 produced a genuinely new partial result. The submission is
therefore "A verified partial result" on #1167, built on Theorem A. The `r = 2` results of
Theorem 13 are not submitted, because their novelty is not confirmed.

**Decision (2026-12-21, evening): two submissions.** The brief asks for one submission per
independent partial result. Theorem A gives two distinct cases of #1167, and each contains
its own open problem of the book:
* `r = 3`: Theorem 9 step 8, through Theorem C(ii). Its flagship instance is Problem
  40.6(ii).
* `r = 2`: Corollary F, through Theorem C(i). Its flagship instance is Problem 40.4.

They share Theorem A. Each submission states this, repeats the lemma so that it can be
read alone, and points to the other. The book notes on p. 251 that (7) implies (17); the
`r = 3` submission says so too.

**Decision (2026-12-22).** The main submission is the independence result ("I think this settles the
problem as stated"). The two submissions about ZFC results are kept as an option for later.

## 5. Reviews

### 5.1 Independent review 1 (subagent; given only the proof text)

Verdict: no false results; all proofs hold in ZFC. It checked the citations (C1), (C5)–(C8)
against the EHR65 scan (pp. 118–127), including that 13.7 holds for singular `b`.

Findings, and what was done:
* **Major.** The case "≥ 2 infinite targets, all singular, `r = 3`" relied on EHMR84 24.1(c),
  then cited only through the erdosproblems summary. *Fixed:* Lemma 24.1 is now quoted from
  the scan (p. 132). We also give an independent proof (zfc-results.md Prop. 7).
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

### 5.3 Independent review 2 (subagent; given only the proof text)

Saved verbatim in `notes/review2.md`. Verdict: every [demostrado] result is correct. The
novelty labels were not: Theorem 6, Theorem 9 steps 7–10, and the claim that (★) was exactly
what remains (M1–M3). Minor items m1–m6 and nits N1–N6 concerned labels, the p. 246
polarity and wording.

All items were applied in the rewrite of 2026-12-21 (commit 3c7e82c), after re-reading the
cited pages myself:
* M1, M2: Theorems 6 and 9 are relabelled as known or easy, with citations.
* M3: (★) is replaced by (★★) (Lemma 40.5 and Theorem 41.1, Exception 2).
* m1–m3: Theorem 5, Theorem 9 step 6 and Prop. 10 are relabelled as known.
* m4: p. 246 now says that relation (8) is positive.
* m5: Theorem 13's novelty is marked as not confirmed.
* m6: the misleading remark is deleted.
* N1–N4: fixed. N5: the citation is now Cor. 21.5 (iii) in Corollary F. N6: the live status
  of #1218 was checked (§1).

### 5.4 Independent review 3 (subagent; given only the proof text)

Launched 2026-12-21 on the new §2 and the rewritten parts (Theorem 9, Corollary F, Lemma
11A, Prop. 16), with a novelty search. Saved verbatim in `notes/review3.md`.

Verdict: no mathematical error and no major finding. Theorem A was re-derived step by step
and checked with an independent exhaustive finite script (0 failures; three mutated
colourings are caught, so the test has power). Lemma B, Theorem C, Corollary D, Theorem 9,
Corollary F and Prop. 16 are correct. Three minor findings and six nits, all applied after
checking each source on the page images myself:
* M1: the new region of Theorem C is `λ = 2^{<κ} > κ` with `2^{2^ν} < 2^{2^{<κ}}` for every
  `ν < κ` ("not attained" alone is not enough: by Easton's theorem `2^{2^{<κ}}` can equal
  some `2^{2^ν}`). Fixed in the statuses of Theorem C, Theorem 9 (step 8) and Corollary F,
  and in the table.
* M2: EHMR84 Corollary 25.9 (p. 145) is now cited as the closest antecedent (zfc-results.md
  Theorem A and Theorem C statuses; §2.1 here).
* M3: Lemma 11A is now marked known (EHMR84 Corollary 17.6, p. 98; Hajnal–Larson 2010,
  Theorem 2.9). Corollary 3A now cites (19.14), p. 108.
* N1–N6: page of the proof of Theorem 29.6 and the book's "(vi)" misprint; "any of the
  conditions"; (C13) is not a proof step; the circular remark after Corollary D rewritten
  with Lemma 19.4; the book's base `κ` versus our `K` in (C14); the injectivity argument in
  Theorem A, step 5.
* Not verified by the reviewer, because erdosproblems.com asks AI agents not to read it:
  the note on #1219 (checked by us in the `teorth/erdosproblems` database, §1) and the
  README's statement about DotCSV (checked on erdosproblemaday.com and GitHub, §1).

### 5.5 Independent reviews 4 and 5 of `counterexample.md` (2026-12-22)

Two instances of Claude Opus 5.6, working separately and without contact, read commit `859626a`. The
first one had the sources and looked mainly at the forcing part; the second one had only the text and
looked mainly at the combinatorics. Reports: `notes/review4.md`, `notes/review5.md`. Both say that the
proof is correct. Findings, all fixed:
* (F7.2) was stated too generally and was false as stated. The proof only used a correct special case.
  It is now split in (a) and (b), and (b) is proved.
* `μ` must be uncountable in 2.2 (for `μ = ω` one would get `χ = ω_1 = 2^ω`, and the Erdős–Rado step in
  6.1 fails).
* Wording: the consistency assumption was missing in two sentences; an unused hypothesis in 4.4(b); the
  range of an index in (F6); a convention about domains in 3.2.

Their programs are in `checks/review4/` and `checks/review5/`. We ran them again: no failure.

### 5.6 Independent review 6 of `positive.md` (2026-12-22)

One instance of Claude Opus 5.6, with the sources. Report: `notes/review6.md`. Verdict: correct after
small fixes. Findings, all fixed:
* a false parenthesis about EHMR84 Theorem 42.1 (it had already been removed);
* Proposition 5 needs the cardinal reading of `κ_α+1`; now stated;
* the description of [D] did not say that its mathematics is the work of OpenAI Codex; now it does;
* exact references for four known lemmas, one step in 1.4(c), notation.

It also compared Theorem 2.1 with the theorems of the book on a symbolic chain of cardinals
(`checks/review6/gch_check.py`): no conflict.

### 5.7 Independent review 7 of the submission text (2026-12-22)

One instance of Claude Opus 5.6 judged the condensed text for the form as the site would, together with
`counterexample.md` and `positive.md`. Report: `notes/review7.md`. Verdict: "VERIFIED", no fatal and no major
finding. Five minor findings and nine small ones, all applied:
* the definition of "typical" (5.4 of `counterexample.md`), read literally, required nothing when `|Z| ≤ 1`;
  now it says which statements are required in that case;
* the history: the sister question for square brackets (§2.3);
* in the submission text: where the measure sequence comes from, in which model the order types are
  computed, a link to the full proofs, and wording.

Its two programs are in `checks/review7/`: a deduction check of 6.1–6.4 that uses only the clauses of 5.4,
with a control for each clause, and a SAT check of Lemma 3.3 for all pairs of arities up to 3. We ran them
again: same result.

## 6. Log

### 2026-12-21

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
* zfc-results.md rewritten: review fixes, exact citations with quotes, Prop. 7 (independent proof
  of 24.1(c) for exponent 4), Props. 10, 14, 16, renumbering.
* Review 2 received (saved in `notes/review2.md`). Re-read EHMR84 Chapter IX on the page
  images (Definition 38.1, Lemma 39.3, Lemmas 40.2, 40.5, 40.7, Theorem 41.1). Confirmed
  that the old novelty claims were wrong (§5.3).
* New idea (§4.6): stepping up Sierpiński partitions through the in-order of the splitting
  tree. Theorem A proved; finite brute-force checks (`checks/zfc_results_theorem_a.py`) found no
  failure in 11,600 random and 18,480,192 exhaustive homogeneous sets.
* Theorem C and Corollary D: EHMR84 Problems 40.4 and 40.6(ii) in ZFC. Literature and
  online searches found no earlier solution (§2.2).
* zfc-results.md rewritten with the new §2 and all review-2 fixes; review 3 launched.
* Evening re-check (§1): erdosproblems.com excludes AI agents (no longer read);
  DotCSV's #1218 and #1168 submissions; no attempt on #1167 anywhere we can see; #1219 is
  Shelah's theorem (wording fixed in zfc-results.md, README, RESEARCH).
* Submission texts drafted (local, `submission/`, not in the repository). Inline formulas
  are Unicode, because the site's KaTeX does not render `$…$`. They were rendered with
  CommonMark (markdown-it): no stray HTML or emphasis.
* README.md and COMPROBACIONES.md rewritten for the current results.
* Night: Theorem 13 checked against EHMR84 §35. Lemma 11 is a special case of Theorem 35.4
  b)(ii) (p. 222), so Theorem 13 is an easy combination of known results; no third
  submission.
* Review 3 received (`notes/review3.md`): no errors; M1–M3 and N1–N6 applied (§5.4).
  Issues #1146 and #1153 of `1337isnot1337/solved-conjectures` read (§1): released, unresolved,
  no overlap.

### 2026-12-22

* Route of §4.7: first draft of the counterexample, then `counterexample.md` (commit `859626a`), checked
  twice line by line before the independent reviews.
* `positive.md` (commit `dd94606`), after reading DotCSV's manuscript; Proposition 2.2 added so that it
  does not depend on `zfc-results.md`.
* Reviews 4, 5 and 6 received and applied (§5.5, §5.6).
* Second novelty search, now for consistency results (§2.3).
* `proof.md` is now the entry to the main result; the old file is `zfc-results.md`.
* Condensed version of the whole proof written for the submission form (at most 20,000 characters),
  reviewed separately (§5.7).
* Third novelty search: Zenodo, the author's copy of Komjáth 2025, the 1974 paper of Erdős and Hajnal
  (§1, §2.3). Nothing about #1167 itself that goes beyond EHMR84.
* Last status check before publishing (§1): nobody has sent or published a solution. The proof in the submission text was
  re-derived once more, line by line, and holds. Repository published.
* After publication: Shelah–Stanley 1993 read in full, more papers of Shelah's archive searched, and a
  bibliographic search in OpenAlex (§2.3). Nothing new; the text of the submission does not change.

## 7. The first verdict, and the Lean project (22 December 2026)

**The verdict.** [erdosproblemaday.com/submission/ce3qa3](https://erdosproblemaday.com/submission/ce3qa3), read at 14:15: UNVERIFIED (one Claude Opus 5.5 referee).

* Found correct: the statement against Formal Conjectures; the negative relation; the counting (7)–(8) of B2; no earlier result was found.
* Not checked: the whole positive relation A(b), that is, the frames (Lemma 1), genericity and Transfer, pure decision for Magidor's forcing (M3), Lemma 3 and the
  clusters of A5; and the case analysis of EHMR84 in B1.
* One concrete remark: `checks/theorem_a_finite.py` tests `zfc-results.md`, not the main theorem. It is now called `checks/zfc_results_theorem_a.py`.

**The plan.** For problem #1218 the same site recompiled a Lean project and accepted what it covered. So we formalized everything that had not been checked:
the proof was cut into theorems of ZFC, each of which is applied in one model.

**What was tried and dropped.** A counterexample without forcing: under GCH and supercompact cardinals, the configuration "`χ` clusters at one level" is
incompatible with a normal colouring `[λ⁺]² → cf λ`; and if `λ` is not a strong limit, the positive relation fails or the question reduces to the case of GCH.

**What was done** (all in `lean/`, about 12,000 lines; no `sorry`, only the three standard axioms):

* the statement of Formal Conjectures, copied; the Erdős–Rado theorem for all finite exponents; the negative relation;
* the Cohen part (frames, genericity, capturing of names), Transfer, typical points;
* Magidor's forcing for a coherent sequence of ultrafilters: pure decision for names of elements of small sets, no new functions on `χ`, `λ` remains a limit cardinal, the generic club;
* coherent sequences from a supercompact cardinal; Solovay's theorem, and with it `μ < λ` with `cf μ = ω` and `2^μ = μ⁺`;
* the levels and clusters, and the positive relation; the conclusion `¬ Statement`;
* Theorem B completely: all cases of EHMR84 that are used, and the walks on a `□_κ`-sequence.

**A simplification found on the way.** In the last model only `|K| ≤ 2^λ` is needed, because the positive relation is monotone in its source. So no chain condition,
no nice names and no computation of `2^λ` are needed.

**What the formalization found in the texts.** No false step in `counterexample.md` or `positive.md`. In `positive.md` 2.1 two hypotheses were not checked explicitly (now they are).

**What is not in Lean.** The choice of the first model, the two passages from a model to a generic extension, the theorems of Laver, Gödel and Jensen, and the interpretation of Lean in ZFC; see `proof.md`, sections 3, 4 and 5.

**Reviews 8–11** (four referees for the new `proof.md` and the Lean project, each followed by a second referee who tried to refute the findings). One serious finding: the theorem `limit_cardinal` was stated in a way that made it trivial. Repaired in one line,
since its proof was right. Two improvements came out of it: the hypothesis is now exactly "a supercompact cardinal is consistent" (only `ℶ_ω(λ)⁺`-supercompactness is used in Lean, and such a `λ` is found by reflection), and the logic of the two passages is checked
in Lean in an abstract form (`Passages.lean`).

**Reviews 12 and 13** (two new referees for the repaired version). No false, circular or vacuous step. One minor point: the text stated Theorem B for ZFC alone, but the Lean theorem is applied below an inaccessible cardinal; now both are said separately.
Two facts that were only in the text are now in Lean: Magidor's forcing is not empty, and it has at most `2^λ` conditions. See `notes/response8-13.md`.

**One more antecedent** (found by review 11, slide checked): D. de Graaf, *Negative step-up results for partition relations*, [slides](https://mathematics.hamburg/spag/ml/MLSeminar/Slides/20210527_deGraaf.pdf), 27 May 2021, slide 19: the converse of the positive
stepping-up lemma, `κ ↛ (λ)^r_k ⟹ (2^{<κ})⁺ ↛ (λ+1)^{r+1}_k`, is not provable: if `2^{ℵ_0} = ℵ_2` and `2^{ℵ_1} = 2^{ℵ_2} = ℵ_3`, then `ℵ_2 ↛ (ℵ_1)²_2` and `ℵ_4 → (ℵ_1+1)³_2`. There the second cardinal is `(2^{<κ})⁺`, not `2^κ`, and the targets are
regular; for such targets the implication of #1167 is a theorem. So this is a different statement.
