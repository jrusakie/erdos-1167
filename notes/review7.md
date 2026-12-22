# Review 7 (independent, final referee: the submission text, judged as the site would) — verbatim

Delegated review (Claude Opus 5.6, maximum effort), 2026-12-22. The reviewer received the text prepared for the
submission form (`submission.md`, 19,288 characters), `counterexample.md` and `positive.md` as of commit `1c3b50e`, and the
rules of erdosproblemaday.com. It did not read the earlier reviews. The report is reproduced below as written. All its
findings were applied afterwards (RESEARCH.md §5.7). The text of the submission is not a file of this repository. The two
programs that the report describes in its section 4 are in `checks/review7/`; we ran them again with the same result. The
two items that the reviewer could not open have been read since then: see RESEARCH.md §2.3.

---

# Referee report 7: submission on Erdős problem #1167

Judged: `submission.md` (19,288 characters), with `counterexample.md` and `positive.md`. I did not open `notes/`, the folders of other referees, erdosproblems.com, or the local copies of its pages. Disclosure: I am an instance of Claude Opus 5.6, the model named as author, so this reading is not the opinion of a different model family.

## 1. Verdict

**VERIFIED.** The submission settles #1167 as this site states it: the implication cannot be proved in ZFC if "ZFC + a supercompact cardinal" is consistent (Theorem A), and it cannot be refuted, because it holds for all parameters in L (Theorem B). I checked every step of the condensed text and of the two long files and found no fatal or major error; the five minor findings concern a definition read literally, one missing reference, one ambiguity, the history, and a missing link, and none of them touches a theorem.

## 2. Findings

**FATAL: none. MAJOR: none.**

### MINOR

**1. A4, definition of *typical*.** Quote: "call w *typical for (k,y,Z,α)* if w ∈ X_k(y,Z) and for all z ≠ z' in Z". Read literally, every clause is vacuous when |Z| ≤ 1, including those without z, z', such as Ê_α(y;w) = R̂_α(y) and Â_α(w) = Â_α(y). But Lemma 3 uses exactly these clauses with Z = ∅ (x₁ and y₂) and with one-point sets Z (x₂ and y₁). The long file has the same wording (5.4, "for all different z,z' ∈ Z"), although its proof gives the intended meaning.
*Repair:* "… if w ∈ X_k(y,Z) and each of these equations holds for all z ≠ z' in Z, as far as they occur in it:". Same change in `counterexample.md`, 5.4.

**2. A1, existence of the measure sequence.** Quote: "built from a coherent sequence of normal ultrafilters U(λ,i), i < χ = o(λ), with all points > 2^χ". Such a sequence need not exist for an arbitrary measurable λ. Here it follows from supercompactness, but the condensed text neither says so nor lists it under "Cited in A". The long file proves it, correctly, in (F6).
*Repair:* add "(it exists as λ is supercompact; see counterexample.md, (F6))".

**3. A4, "Order types ℶ₁₁(λ)⁺, ℶ₆(λ)⁺, (2^λ)⁺ for X₀, X₁, X₂ suffice."** A1 has just said "In V … 2^λ = κ". Read in V, (2^λ)⁺ is larger than κ, and no subset of κ has that order type. The cardinals are meant in V₀, where A2 works.
*Repair:* insert "(computed in V₀)".

**4. Section C, "We found no earlier result of this kind."** This omits the closest precedent. Problem 17 of the 1971 list (p. 25) asks the same stepping-up question for the square-bracket relation (its second exponent is printed r, evidently for r+1). Erdős and Hajnal, *Unsolved and solved problems in set theory* (1974), p. 274, write: "A positive answer cannot be proved since e.g. assuming G.C.H. this would imply … which is independent", and then: "It seems likely that a very general form of the stepping up lemma is true in L but we do not know if anyone has worked out the details yet." So the independence of the sister question, and the expectation behind Theorem B, were in print. This does not contain Theorem A: it concerns another relation and does not affect the ordinary one, whose Problems 1–5 "did not change" (p. 269).
*Repair:* "We found no earlier result of this kind for this relation. For the square-bracket relation, Erdős and Hajnal (*Unsolved and solved problems in set theory*, 1974, p. 274) noted that a positive answer to the analogous Problem 17 of 1971 cannot be proved, even with GCH, and expected a general stepping-up lemma in L. EHMR84 leaves our question open (p. 144)."
Before publishing, the author should also consult Komjáth, *The Erdős–Hajnal problem list*, Bull. Symb. Logic 31 (2025), the current survey of this list, and two GitHub items that a web search returned: the repository `lean4human/L4H-20261217-003548-C547-CardinalPartitionNegativeSteppingUp` (17 December 2026) and issue 1153 of `1337isnot1337/solved-conjectures`. I know only their titles, so I cannot say whether they matter for priority.

**5. No link to the proofs.** Section 0 says "The full proofs are in counterexample.md (A) and positive.md (B)", and section C refers to `notes/` and `checks/`, but no address is given. The condensed text alone is not enough for a check (section 3), so an outside reader needs one.
*Repair:* "Full proofs, modulo the theorems cited in C, are in counterexample.md (A) and positive.md (B): \<URL at a fixed commit>. Below they are condensed." This also gives the result the label that the site's guide asks for.

### NIT

1. §0, "We take the intended form of the question (Erdős–Hajnal list; Formal Conjectures `erdos_1167`)". Problem 2 of the list (1971, p. 20) prints neither γ ≥ 2 nor κ_α > r. Write: "We take the question (Erdős–Hajnal 1971, Problem 2) as stated in Formal Conjectures, `erdos_1167`:", and later "Large targets do no harm:" for "In the intended form large targets do no harm:".
2. A1/A2: "supp p" is never defined. After "of size < λ" add "; supp p ⊆ κ is the projection of dom p".
3. (G), "because the supports are pairwise disjoint": this is a density argument. Write "by density: conditions have size < λ and the supports of the r_w are pairwise disjoint."
4. Lemma 1: write "S∗(u) = {x_t(ι) : t ∈ [X^h]^{≤3}, t[ι] = u}". With t from X∗ only, the bijections could be undefined near the least points of X∗. For the same reason write "nonzero limit type", as the long file does.
5. Lemma 3: write "Otherwise, as (2^ω)⁺ < χ, there are (2^ω)⁺ many b > b₀". This inequality is what makes the argument work, and it is not mentioned.
6. A5: B_ζ(·) is not defined when M_ζ = ∅. Write "let H(j,ζ) = ∅ and B(j,ζ) = λ".
7. Claim, last item: "sup α_j = λ. So otp H = λ" needs one more reason. Write "As proper initial segments of H have size < λ, otp H = λ."
8. B2, (6): "By Erdős–Hajnal–Rado there is" gives no place. It follows from the bipartite form in which EHMR84 states Theorem 20.2 (p. 110). Write "By EHMR84, Theorem 20.2 (bipartite form), there is".
9. A4: "Then a(y) ∈ V" → "Then a(y) ∈ V by (M2)".

I applied all these changes to a copy in memory. The result has 19,994 characters if the URL has 90; if it is longer, shorten the last sentence of the bullet "at least two infinite targets" in B1.

## 3. Condensed text against the long files

I found no contradiction between them. The condensed text cannot be checked on its own at these places, and the long files close each gap: existence of the measures (F6); facts (M1)–(M3) (F7, 2.3–2.6); "Moving points one at a time we see" in Lemma 1 (Claims A and B in 3.3); the size computation for X₀, X₁, X₂ (section 5); and, in B1, the cases r = 2 with at least two infinite targets, and with one (`positive.md`, 1.1–1.4 and 2.1).

## 4. What I verified, and how

### Part A (by hand, line by line)

- **Model.** P is λ-directed closed with the λ⁺-c.c.; V_λ and the small sets do not change; 2^λ = κ in V and W; ν = ℶ_ω(λ) reflects to μ with (2^ω)⁺ < μ < χ = μ⁺.
- **(F6).** In (i), the factor map from Ult(V,D) to N fixes subsets of λ, so h represents j(h)(λ). In (ii), coherence holds at λ, at the points of A_j, and below.
- **Magidor forcing.** Definitions and facts agree with Benhamou–Gitik, §1. (F7.2)(b) follows from their Proposition 1.4, and the file's own proof is also correct. Their standing hypothesis on o(κ) holds, because o(λ) = χ lies below all points. The generic club has type ω^χ = χ.
- **2.5, 2.6.** Only fewer than λ sentences are decided. τ_α is an M_α-name, and P(χ) and R do not change.
- **Lemma 1 / 3.3.** Erdős–Rado is applied with at most 2^λ ≤ ν colours. I checked disjointness, well-defined bijections, extension, (C1) and (C2).
- **Transfer / 4.4(b).** I tried to break it by taking w° outside X∗, by letting the two supports meet, and by letting p use new coordinates. It survives: s_w is a function, the part of s_w off w lies in q ∪ p, and (G) is applied to the frame Φ∗.
- **Lemma 3 / 6.1.** In both cases all four triples are right, and so are the memberships that the layers require (y₂ ∈ X₂ ⊆ Lim₁, y₁ ∈ X₁ ⊆ Lim₀).
- **6.3, 6.4.** Normality, ρ_ζ < λ, H_i ⊆ Z(j,α_j) for i < j, safety of the sets B(j,α_j), and all index patterns, including i = χ and k = χ.
- **Part (a).** A 0-homogeneous set of size λ meets χ many blocks, and W has no new subsets of χ.

**Consistency with known ZFC theorems.** The result respects EHMR84 Cor. 25.7, which forces 2^ω < χ; the proof needs (2^ω)⁺ < χ. EHMR84 (24.5), applied to (a), refutes the analogous statement with two targets λ. The proof breaks there as it should: it uses that no colour ≠ 0 has a homogeneous 4-set. Relation (24.4) needs a regular infinite target, and λ is singular in W.

### Mechanical checks (my own scripts, not those of the author)

- **Lemma 1.** SAT encoding of "equality of x_t(ι), x_r(ι') depends only on the relative position of t and r", with all transitivity constraints on up to 9 points. For all ten pairs of arities ≤ 3, a violation of Claim A, of Claim B, or of well-definedness of the bijections is unsatisfiable. The control, which must be satisfiable, is.
- **Lemma 3 and final Claim.** Congruence closure using only the clauses of *typical*. Both cases of Lemma 3 give the four required equalities. For four clusters of four points plus y, all 680 triples reduce to colour 0, given l_b(v_j) = r_b(v_j) = 0 and the remark that an infinite homogeneous set has colour 0. After deleting any one of the seven clauses, at least one of these conclusions fails, so the check is not vacuous.

These checks cover the finite combinatorics only, not the forcing.

### Part B (by hand)

- (7), (8), the colouring and the final contradiction are correct. (6) follows from Theorem 20.2, because for |A| = τ the set of β with e(α,β) = 0 for all α ∈ A has size < χ.
- In `positive.md`: 1.1–1.4, all cases of Theorem 2.1 (the list is complete), Proposition 2.2, (K1)–(K7) against the sources, and both directions of Proposition 5.

### Statement and independence

The quantifiers agree with the site: r ≥ 2 finite, γ ≥ 2, λ infinite, all κ_α > r, cardinal addition. Infinitely many colours are allowed there, and the counterexample uses ω colours, with r = 2, κ₀ = λ and κ_n = 3. In W, 2^λ is computed in W and equals κ. Part (b) gives a set of order type λ+1, which is more than the cardinal target λ, so the reading of "+1" does not matter for κ₀. I found no hidden stronger hypothesis. Unprovability needs Con(ZFC + supercompact), as the title says; irrefutability needs only Con(ZFC), by Gödel and Jensen. The text rightly says that #1218 (under GCH) is not decided.

### Citations (compared with page images)

Correct: EHMR84 pp. 109, 110, 113, 115, 132, 138, 142, 144, 227, 233 (the quotation is exact), 259–260; Erdős–Hajnal–Rado 1965 pp. 124, 127, 131; Erdős–Hajnal 1971 p. 20; Hajnal–Larson, Theorem 2.11 and Question 2.12 (preprint); Shelah–Stanley 1987 (pairs only); Benhamou–Gitik §1. The description of DotCSV's manuscript agrees with its README and paper, and the credit given is fair.

### Priority

I know of no paper that contains Theorem A. The nearest in arXiv abstracts are Garti–Hayut–Shelah, 2502.16625 (λ⁺ ↛ (λ⁺,(3)_θ)² without GCH; pairs), and Garti, 2609.11239 (*Quadruples and cubes*). Neither abstract states a failure of the stepping-up lemma. My network use was limited to a literature search and arXiv abstracts.

## 5. What I could not verify

- The originals of Laver 1978, Solovay 1974 and Jensen. I used the theorems in their standard form.
- Shelah–Stanley 1993, "concern pairs". The file `math_9201244.pdf` is a different paper (Sh:288), and an arXiv search found no entry for it.
- The text of Komjáth 2025 (only the abstract page and the references are available locally), and the GitHub items named in finding 4.
- The two web addresses in section C, DotCSV's Lean files, and the contents of `notes/` and `checks/`.
- Three "cf." references in `positive.md` (EHMR84 Cor. 19.7 and Theorem 35.4; 1965 paper, pp. 113–114). The statements are proved in the file.

## 6. What would change the verdict

Nothing further is needed for VERIFIED. Since author and referees are the same model, the most useful next step is a reading by a set theorist or by a different model family, above all of (F7), 3.3, 4.4(b) and 6.1 in `counterexample.md`.
