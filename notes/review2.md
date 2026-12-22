# Review 2 (independent, hostile referee) — verbatim

(`proof.md` here is the file that has been called `zfc-results.md` since 2026-12-22.)

Delegated review (Claude Opus 5.5, maximum effort), 2026-12-21. The reviewer received only
`proof.md` (version 317326a plus the (C8) edit) and the sources folder, read-only. Its page
renders are in `sources/img/review2/` (not in the repository). The report is reproduced below
without changes.

---

I've finished the review of `proof.md`. Everything stayed read-only: the only files written are page renders under `sources/img/review2/`.

**Bottom line:** every result tagged [demostrado] is mathematically correct, with a complete proof. Several novelty and "open" labels are not honest, though. Theorem 6 is a two-line consequence of EHMR84, and EHMR84 already narrows (★) to a single relation.

## 1. Verdicts

- **Fact L:** correct.
- **Fact M:** correct. I recomputed all eight δ-pairs.
- **Prop 1:** correct.
- **Lemma 2:** correct (NIT N1).
- **Lemma 3:** correct.
- **Cor 3A:** correct.
- **Lemma 4:** correct.
- **Theorem 5:** correct. The novelty statement is wrong (m1).
- **Theorem 6:** correct. 13.7(c) really needs no regularity, and Case 1, Case 2 and the Lemma 3 contradiction all hold. It is **not new** (M1).
- **Prop 7:** correct. Claims A–C hold; the finite-target step works for both the all-up and the all-down index maps; no regularity is used.
- **Lemma 8:** correct. (T1)–(T5) hold, including the uniqueness induction.
- **Theorem 9:** correct as stated ("NSU holds except possibly in (★)"), and the case split is exhaustive. The claims "steps 7–10 new" and "(★) is exactly what remains, open" are false (M2, M3).
- **Prop 10:** correct. It is already EHMR84 Cor 25.4(iii) (m3).
- **Lemma 11:** correct. The support count holds, and κ ≤ σ(κ,μ) for limit κ > μ.
- **Theorem 12:** correct, and honestly labelled known.
- **Theorem 13:** correct in cases 1–6 and in (a)–(c):
  - case 6: λ ≤ σ(κ,μ) ≤ κ;
  - (b): both subcases go through via Hausdorff;
  - (c): correct under GCH.
  - Wording issues: m5, N2.
- **Prop 14:** correct. In (i), ν⁺ is regular and below κ\*. In (iii), θ⁺ ≤ κ_{α₀} is regular. The hypotheses of (C4) a) are met, and (ii) needs no infinite target.
- **Prop 15:** correct. Part 1 gives the bound θ + |B_j| < κ and rules out triangles of colour 1+i. In part 2, every type of triple in the comb gets f = 0.
- **Prop 16:** (a), (b), (c) are correct. The closing paragraph misreports p. 246 (m4).

## 2. Findings

There is no mathematical MAJOR: no claimed result is false and no proof has a real gap. The three MAJOR items below are false claims about novelty or the state of the art.

### MAJOR

**M1. Theorem 6 is not new.** Location: Status, lines 201–214; table line 698.
- **Why:** EHMR84 gives it in two lines.
  - Cor 19.8(15), p. 109: for singular λ = Σ_{ξ<cf λ} λ_ξ with 3 ≤ λ_ξ < λ, 2^λ ↛ (λ_ξ)²_{ξ<cf λ}. Hence 2^κ ↛ (κ)²_{cf κ}.
  - Thm 25.1(4), p. 138: κ ↛ (λ)^r_τ with τ < λ gives κ ↛ (λ, r+3)^{r+2}. Take r = 2 and τ = cf κ < κ.
  - The book proves Cor 25.5, which the Status quotes, by the same route via 25.1(4) (p. 142). The author says they read §25.
  - For strong-limit κ, Lemma 40.5(ii) (p. 249) gives it directly. For other κ, it is (C1)+(C6), which is the document's own step (e1).
- **Fix:** relabel it "Known: immediate from EHMR84 Cor 19.8(15) + Thm 25.1(4); the proof here is an independent ZFC adaptation of EHR65 Thm 13". Remove or amend "We did not find the ZFC statement…".

**M2. Theorem 9, steps 7–10 are not new.** Location: Status line 391 ("Steps 7–10 are new here as a ZFC result. Their main new input is Theorem 6") and lines 394–395 ("What is new is that the whole reduction works in ZFC"); table line 698 ("new in ZFC").
- **Why:**
  - It follows from M1.
  - Step 8 (e1) is EHMR84 Lemma 40.2 (p. 244). Its proof gives κ ↛ ((L₃^{r−2}κ)⁺, r+1)^r. With κ = 2^λ and r = 4, this yields 2^λ ↛ (ν⁺, 5)⁴ whenever L₃²(2^λ) ≤ ν, in particular whenever λ ≤ 2^ν.
  - Steps 2–6 are Case 1 of the proof of EHMR84 Lemma 39.3 (pp. 242–243). Its exception (8) is exactly "ϑ < ω, one singular infinite target, all others finite", which is where step 5 starts.
  - Def. 38.1a (p. 234) defines ns(r, λ̄), which is exactly "NSU for every λ". §§38–41 study it systematically, and Theorem 41.1 (pp. 253–256) summarises it.
- **Fix:** relabel steps 7–10 as "an easy combination of known results: EHMR84 Lemma 40.2, Cor 19.8(15) + Thm 25.1(4), standard Erdős–Rado ramification", and change the table to known/easy.

**M3. "What remains is exactly (★)" is false as a state-of-the-art claim.** Location: step 10 (line 383), Status line 395, Remarks line 443 ("(★) is a genuine open case"), table line 699 ("open").
- **Why:** EHMR84 already settles most of (★). Call "outer attainment" the case 2^{2^ν} = 2^{2^{<κ}} for some ν < κ.
  - **Outer attainment:** step (e1) works verbatim, because it only needs 2^λ ≤ 2^{2^ν}.
  - **Otherwise** (2^{2^ν} < 2^{2^{<κ}} for all ν < κ): then L¹ = L₃(2^λ) = 2^{<κ} and L² = κ, and condition (12) of Lemma 40.5 holds (2^{<κ} = L¹, and κ ↛ (κ)²₂ since κ is singular). With λ₀ = κ, Lemma 40.5 (p. 249) gives 2^{2^{<κ}} ↛ (κ,6)⁴ by condition (i), and 2^{2^{<κ}} ↛ (κ,5,5)⁴ by condition (v). The book lists exactly these relations for ℵ_ω and ℵ_{ω₁} on p. 251, the page that Prop 10's Status quotes.
  - So NSU holds in (★) except when γ = 2, the finite target is 4, and outer attainment fails. There NSU is the single relation 2^{2^{<κ}} ↛ (κ,5)⁴. This is EHMR84's Exception 2 in Theorem 41.1 (p. 255, with r = 4), which the book says "leads to Problem 40.6" (p. 256).
  - Theorem 9 as stated remains true.
- **Fix:** replace (★) in the Status, table and Remarks by (★★):
  - exactly one infinite target κ, and it is singular;
  - γ = 2, with finite target 4;
  - λ = 2^{<κ} > κ;
  - 2^{2^ν} < 2^{2^{<κ}} for every ν < κ (this implies the inner condition).

  Cite Lemmas 40.2 and 40.5 and Thm 41.1 (Exception 2). Weaken step 8's hypothesis to 2^λ ≤ 2^{2^ν}, and extend lines 355–356 with "…or 2^{2^{<κ}} attained".

### MINOR

**m1. Theorem 5's step 4 case is in the literature.** Location: Status lines 193–194 ("We found no statement of this case in the literature"); table line 702.
- **Why:** the case "one regular infinite target, infinitely many finite colours" is in the proof of EHMR84 Lemma 39.3, Case 2, last paragraph (p. 243). It uses (24.4) of Lemma 24.1 (= C5) plus ≪-absorption, exactly as step 4 does.
- **Fix:** relabel it "known (Lemma 39.3, p. 243)"; step 3 is trivial.

**m2. Theorem 9 step 6 is known, not just "easy".** Location: line 390 and table line 697; also step 4 when γ is infinite.
- **Why:** it is Case 1 of the proof of Lemma 39.3 (p. 243): (24.3) (= C7) plus ≪-absorption.
- **Fix:** label it "known" with that citation.

**m3. Prop 10 is EHMR84 Cor 25.4(iii).** Location: Status, lines 406–411.
- **Why:** Cor 25.4(iii) (p. 141) states that cf κ ↛ (cf κ)²₂ ensures 2^{<κ} ↛ (κ,4)³. For regular θ, Prop 10's hypothesis θ ↛ (θ,4)³ is equivalent:
  - Thm 25.1(3) with τ = 2 gives one direction;
  - Ramsey for θ = ω and weak compactness for uncountable θ give the other.
- **Fix:** label it "Known: EHMR84 Cor 25.4(iii)". The proof can stay as an illustration.

**m4. p. 246 is reported with the opposite polarity.** Location: lines 676–678.
- **Why:** for ℵ_ω, the book derives from Shelah's Cor 27.4 the **positive** relation (8), 2^{2^{<ℵ_ω}} → (ℵ_ω,ℵ_ω)³. So the ℵ_ω analogue of (7) is refuted, not derived, and the hypothesis of #1167 fails there.
- **Fix:** state the opposite answer and keep the explanation cf = ℵ₀ versus ℵ₁.

**m5. "Theorem 13 settles it" overstates.** Location: Status lines 568–572.
- **Why:** under GCH, (a)–(c) together cover exactly cf κ ≤ μ⁺, which EHR65 already handled; line 573 itself says (c) follows from EHR65 Thm 14 + Lemma 11. The part ErHa71 cannot prove even under GCH is cf κ > μ⁺ (their Problem 1 = #1218), and Theorem 13 does not touch it.
- **Not confirmed either way:** the novelty of case 6 and of (a)–(b), and the "open" rows on lines 708–709. Neither the author nor I read EHMR84 §17 or §35 (Lemmas 35.2–35.3 and Thm 35.4, the r = 2 results that Thm 41.1(iii)–(v) rely on).
- **Fix:** say that Theorem 13 gives ZFC versions of sub-cases that were settled under GCH, and that the GCH-open part remains open. Check §§17 and 35 before keeping "new".

**m6. A remark suggests a route that is known to be closed.** Location: Remarks lines 441–442.
- **Why:** in (★), L₃(2^{<κ}) = κ, so Lemma 40.5 with r = 3 gives 2^{<κ} ↛ (κ,5)³ and 2^{<κ} ↛ (κ,4,4)³. For ℵ_ω both are listed on p. 251. The antecedent "such relations hold for all k and all n_i ≥ 4" is therefore false for every κ in (★); only (κ,4)³ is open.
- **Fix:** delete the remark, or restrict it to the single relation (κ,4)³.

### NIT

- **N1** (line 19): composing a colouring with an injection of colour sets requires carrying the targets along with the colours. Lemma 2 does this correctly; say so in the convention.
- **N2** (line 523): since κ is singular, "κ ≤ μ⁺" is equivalent to κ ≤ μ. Say so.
- **N3** (line 72): 13.7(c) runs onto p. 121, not only p. 120.
- **N4** (lines 5–6): the header promises a known/new label for every result, but Props 14–16 have none.
  - Prop 14 (i) and (iii) are easy.
  - For Prop 16(c), the book itself presents (17) as a case where the stepping-up Cor 40.1 cannot be applied even though the hypothesis 2^{<ℵ_{ω₁}} ↛ (ℵ_{ω₁},4)³ holds (p. 251).
- **N5** (line 670): cite EHMR84 Cor 21.5(iii) (pp. 116–117) for 2^{<ℵ_{ω₁}} ↛ (ℵ_{ω₁},ℵ_{ω₁})².
- **N6** (lines 684–685): the saved `erdosproblems_1218.html` contains no status text, so I could not confirm "listed as open". The statement on that page does match.

## 3. Citations checked on page images

**EHR65** (all match):
- Thm 11, p. 124 → (C1).
- Lemma 5B, p. 125 → (C6).
- Lemma 5D, p. 126 → (C7).
- Lemma 5E, p. 127 → (C5).
- §13, pp. 118–121 → (C8): 13.2, 13.6(a)(ii), 13.7(c) with no regularity, and 13.8 needing b = b′ (page nit N3).
- 11.6(ii), p. 116 → Fact L.
- 11.5(i), p. 115 → Lemma 3.
- Thm 13, p. 128, and its only GCH step on p. 129 → Theorem 6 Status.
- Thm 14, p. 129 → GCH version of Thm 12.
- Thm 10, p. 117 → (C11) parenthetical.
- Problem 2, p. 131 → "already EHR65 Problem 2".

**ErHa71 p. 20:** all quotes and Problems 1–2 match.

**EHMR84:**
- Lemma 24.1, p. 132 → (C4) verbatim, and clauses (3), (4), (6) as (C7), (C5), (C1): match.
- Thm 20.2, p. 110 → (C11): matches. §8.8 (pp. 60–61) shows the class (κ:λ) of complete bipartite graphs is unordered, so the step from the bipartite to the ordinary relation is valid.
- p. 144: (15), (16), Problem 25.8 and the "Lemma 24.1 is not applicable" quote, plus Cor 25.7 → (C10): match.
- Cor 25.5, p. 141 (weak power) and its proof on p. 142: match.
- p. 142, relation (11) and the restatement of Problem 22.2: match.
- Problem 22.2, p. 122: matches. It is phrased negatively; the book links it to (16)(a) on p. 251.
- Problem 40.4 (7), p. 245: matches.
- Problem 40.6 (16)–(17) and the open-problem quote, p. 251: match, verbatim.
- Shelah's Cor 27.4 as quoted on p. 117: matches.
- **p. 246: does not match (m4).**

**Local copies:** `erdosproblems_1167.html` lists the five cases (match). `erdosproblems_1219.html` says Hajnal's conjecture "remains open", citing Komjáth (match). `FC_1167.lean` has the hypotheses r ≥ 2, γ ≥ 2, κ_α > r (match).

**Sources behind the findings**, also checked on page images: EHMR84 Cor 19.8 (p. 109), Thm 25.1 (p. 138), Cor 25.4 (p. 141), Def 38.1 (p. 234), Thm 38.5 (p. 238), Lemma 39.3 (pp. 242–243), Lemma 40.2 (p. 244), Lemma 40.5 (p. 249), Thm 41.1 (pp. 253–256), Cor 21.5 (pp. 116–117).

## 4. Overall verdict

**As mathematics, yes:** every result labelled [demostrado] can be declared verified. The MINOR and NIT items do not affect validity.

**As a statement about the state of the art, not yet.** Before the document says what is new or open, these must be corrected:
- the novelty of Theorem 6 (M1);
- the novelty of Theorem 9 steps 7–10 (M2);
- "(★) open", which should become (★★) = Exception 2 (M3);
- the labels of Theorem 5, Theorem 9 step 6 and Prop 10 (m1–m3);
- the reading of p. 246 (m4).

After these corrections, what is left of the author's own may be just the bookkeeping in Theorem 13 (case 6, (a), (b)). Its novelty stays unconfirmed until EHMR84 §§17 and 35 are checked.
