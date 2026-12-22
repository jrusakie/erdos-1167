# Review 13: the statements of Lean against the text, and `Passages.lean`

Report of an independent AI referee (Claude Opus 5.6) about commit `640fde2`, 22 December 2026. The referee did not write the proof and was asked to refute it. The text is verbatim; only a local path was removed.

## Verdict

I found no vacuous statement and no mismatch between Lean and the text on this front. The repaired limit_cardinal now says what section 5.3 uses. Every theorem restated in Check.lean has real content, and each says at least what sections 4 and 5 use. Every hypothesis of the two theorems in Passages.lean is true for the real extensions and justified in proof.md. The Passages hypotheses hlim, hV, hrow, hgen and hstep follow from the theorems as stated. I checked this in Lean in the absolute form (P0 = all conditions, 'belongs to the smaller model' = True). The passage to the relativised form uses only fact (1) and absoluteness. All fields of CohenExtension and MagidorExtension are correctly checked in 4.4 and 5.3. What remains is five NITs of wording or documentation. My test files T2.lean and T3.lean are in [local path]. The theorems named below compiled there with only the three standard axioms; T2.lean itself still ends with an error in a first version of F_cap, which is proved in T3.lean. The repository was not modified.

## Steps

* **Check.lean: Statement and Theorem B (statement_of_gch_of_square)** — correct. Statement unfolds by Iff.rfl to the displayed formula. Square is the usual square principle: C_t is closed and unbounded in t, has order type at most kappa, and is coherent at limit points. It is assumed only for singular kappa, so the hypotheses hold in L and are not contradictory.
* **Check.lean: directed_closed** — correct. It covers every directed set of fewer than lam conditions, including the empty one. This is what Laver's theorem and fact (1) need.
* **Check.lean: frames_nonempty, exists_highCof_gt** — correct. The cardinal hypotheses hold for W_n = (nu_n)^+, K = B = W_3, L = lam. HighCof is not trivial: it fails at the least element and at successors when L is infinite. It says cf(y) >= lam, which is what the field lim uses.
* **Check.lean: forces_isGen, ground_rows** — correct. Both are real density statements for all p. Lean test: from them I derived the density halves of hgen and hrow with P0 = all conditions (A_hgen, A_hrow). The InD halves are definability in V0. In hgen this uses that Z and the relevant part of r lie in V0, which 4.4 says.
* **Check.lean: ground_step / ForcesCaptures** — correct. It is not true for trivial reasons. In Lean (F_cap), ForcesCaptures is false for every frame and every family of constant names with at least lam points w such that phi{w} != phi{y}. The Passages hypothesis hstep follows from ground_step as stated (A_hstep), and nu_{n+1} = expn nu_n 5 matches section 4.1.
* **Check.lean: theorem_V and the definition Forces** — correct. C.Cnd top is nonempty (B_cnd) and constant names exist (cname), so no quantifier ranges over an empty type. For constant names, Forces implies the homogeneity statement about the colouring itself (E_forces), so it is not trivially true. L is given explicitly, so the clause on #(Iio b) concerns the right lam. The hypotheses are those of 4.2, and bethOmega is a supremum of a bounded family, so it has no junk value.
* **Check.lean: dense_decide** — correct. It gives one p' that decides all chi names, as 5.2 uses. It is false for an arbitrary preorder: for the finite-sequence collapse no condition decides all entries (D_decide).
* **Check.lean: limit_cardinal (repaired)** — correct. The clause #(Iio b) < #(Iio d) excludes d = 0, so names for elements of d exist and the missed value s is meaningful. The clause about names is false for a collapse of any nonempty S (D_limit), so it is a real property of Magidor's forcing. With (2) and (3) it gives |b| < |d| in W, exactly as in 5.3.
* **Check.lean: exists_club** — correct. The relation pt cannot be trivial. For the trivial forcing the four clauses would already give a cofinal strictly increasing map I -> L (G_club), which is impossible in V since lam is regular and chi < lam. The four clauses are exactly what the three club fields need.
* **Check.lean: MagidorExtension.relations and not_statement** — correct. targets a b is (a,b,b,...) indexed by omega. The hypotheses are the facts of 5.2 plus the structure. They cannot be shown consistent in ZFC alone, but the text supplies the model. The conclusion includes that lam is a singular limit cardinal, as Theorem A says.
* **Passages.exists_magidorExtension: hypotheses** — correct. hG, hne and h3 are fact (3); h2 and h2' are fact (2); habs is V contained in W; hV is theorem_V read in V; c1-c4 are exists_club; hlim follows from limit_cardinal (A_hlim); d1-d7 are sets defined in V from parameters in V. Forces is literally ForcesV with trivial predicates (A_hV). All hypotheses together are satisfiable: Lean instance C_inst with K = WithTop N, L = I = N and trivial forcing. None is as strong as the conclusion.
* **Passages.exists_cohenExtension: hypotheses** — correct. hP and d1 follow from (1); h3 is (3); h2 is (2) with X = [K]^{<omega} x L; d2 and d3 are definable in V0 from s', c, y, t, a. hnon and hlim are the fields themselves, but they are V0 theorems transferred by (1). hrow, hgen and hstep assert density in V0, not that g contains a condition. All are true in the real extension, hence not contradictory. Both Passages theorems use only the three standard axioms.
* **Section 4.2: conditions and names of V versus V0** — correct. Every condition of V is equivalent to one of V0, because only val on dom matters and dom has size < lam. The text's lifted name agrees with Passages.lift by monotonicity, and mono, func and dense are proved there.
* **Section 4.4, field by field** — correct. dir, small, row, row_ne, nonempty, lim, gen and step are all treated. The transfer of HighCof uses (1) and is flagged for gen and step. In step the density set of (4) is in V0. The second density argument below q' is correct, since every q1 <= q' decides the same bits.
* **Section 5.2** — correct. dense_decide with (2) and (3) puts every f : chi -> S in V when |S| <= 2^chi. This preserves mu, chi = mu^+ = 2^mu and cf(mu) = omega. |K| <= 2^lam is upward absolute as an injection.
* **Section 5.3, field by field** — correct. dir, club (three clauses), lim and eval match the structure. In lim, d is nonempty, so |d| <= |b| gives a surjection; the missed value s contradicts a common extension in G. In eval both alternatives of Forces are translated clause by clause.

## Findings

**13.1 (NIT).** proof.md section 4.4, field `step`, formula (4) (line 131) and the sentence before it

*Claim.* 'Both names' is never defined, and the restrictions y not in t and |t| <= 2, which ground_step needs and the field contains, are not stated.

*Suggested change.* Write: 'let y, a and t with y ∉ t, |t| ≤ 2 be given', and in (4): '... forces the value b for both names Fd (t ∪ {w}) a and Fd (t ∪ {y}) a'; add 'in the same position as y (with Z = t)'.

**13.2 (NIT).** proof.md section 5.3, field `eval`, second alternative (line 167)

*Claim.* 'if q ∈ G there is one of the former in G' omits q <= p. The homogeneity clause of Forces holds only for q <= p, and the field asks for it only for q in G with q <= p.

*Suggested change.* Write 'if q ∈ G and q ≤ p, there is one of the former in G'.

**13.3 (NIT).** proof.md section 3 (lines 63-64), description of Passages.lean

*Claim.* The list of facts is not complete. exists_magidorExtension also assumes habs (an injection of V belongs to W), which is none of (1), (2), (3), a theorem of the table, or 'sets defined in the smaller model belong to it'. It is trivially true.

*Suggested change.* Add 'and the smaller model is contained in the larger one'.

**13.4 (NIT).** lean/Erdos1167/Passages.lean, comment at line 131 (hypotheses hlim, hgen, hstep)

*Claim.* The comment says these are the ground theorems applied in V0. As written they speak of HighCof in V and, in hgen, of all Z and r in V, so they are those theorems plus fact (1). Section 4.4 says this correctly, but the comment hides that this use of (1) is assumed and not checked.

*Suggested change.* Change the comment to '... applied in V₀, together with (1): HighCof is the same in V₀ and V, and Z and the relevant part of r belong to V₀'.

**13.5 (NIT).** proof.md section 7 (line 201) and lean/Check.lean

*Claim.* The command is said to print the statements and the axioms. Check.lean contains only `example`s, which print nothing, and `#print axioms`. It also does not cover the two theorems of Passages.lean, although 4.4 and 5.3 cite them as checks. I ran #print axioms on both: only the three standard axioms.

*Suggested change.* Write '# checks the restated theorems and prints their axioms', and add `#print axioms Passages.exists_cohenExtension` and `#print axioms Passages.exists_magidorExtension` to Check.lean.

## Not checked

* Whether Statement and cardinalPartitionRel are a faithful copy of the upstream Formal Conjectures file (no comparison with the network source).
* A full lake build from scratch, and a run of Check.lean itself. I used the existing build and printed axioms only for the two Passages theorems and my own tests, which use limit_cardinal, forces_isGen, ground_rows and ground_step. I did not print the axioms of theorem_V, relations, not_statement or Theorem B.
* The Lean proofs of Theorem B and of the positive relation (Positive, Levels, Clusters, Typical, Supercompact, Solovay, Cases, SquareCase); I read only the statements that sections 3 to 5 use.
* The quoted theorems of Laver, Gödel, Jensen and Carneiro, and the reflection argument (0) in 4.1, beyond a plausibility reading.
* A Lean instance showing that the hypotheses of exists_cohenExtension are jointly satisfiable; I argued this only from the real Cohen extension.
* The folder notes/ (excluded by the rules), counterexample.md, positive.md, RESEARCH.md and COMPROBACIONES.md.
