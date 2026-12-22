# Review 12: the choice of `λ`, section 3, and the models in which Lean is applied

Report of an independent AI referee (Claude Opus 5.6) about commit `640fde2`, 22 December 2026. The referee did not write the proof and was asked to refute it. The text is verbatim; only a local path was removed.

## Verdict

On this front the proof is correct. I found no false, circular or vacuous step. The independence statement follows from (SC), and Theorem A follows exactly as stated in section 2. phi(lambda) is a parameter-free first-order formula with bounded quantifiers, fact (0) is right, the theta_n are available in V0, V and W, and every hypothesis of theorem_V, of Ground.lean and of forces_isGen holds for the chosen lambda.

There is one real mismatch of the 'text says more than was proved' kind, and it is MINOR. Theorem B is stated in section 2 as a theorem of ZFC. The Lean argument proves it only for the sets of rank < theta_0 in a model with inaccessible cardinals. That is enough for the independence under (SC), but not for the unconditional sentence.

The other points are NITs. The main one is that the Lean theorem `directed_closed` is cited for Omega, although Omega lies above theta_0, so the rule of section 3 does not license that use. The mathematical fact is trivial.

What I ran: the compiled files are not older than the sources, the compiled `limit_cardinal` is the repaired one, 13 theorems used in the text have only the three standard axioms, and Magidor's forcing P is nonempty with at most 2^lambda elements.

## Steps

* **Section 2, Theorem A, as stated and from (SC) only** — correct. MagidorExtension.relations gives aleph_0 < #L, cof < #L, closure under successors, the negative relation for (lambda,(3)_omega)^2 and the positive one for 2^lambda. `targets a b` is (a,b,b,...) indexed by omega. Its hypotheses are supplied by 5.2 and 5.3. All objects are sets of rank < theta_0, and theta_0 is a strong limit above 2^lambda in W, so the relations are the same in V_{theta_0} and in W.
* **Section 2, Theorem B, as stated** — NOT AS STATED. The Lean theorem with the interpretation of section 3 gives Statement only for V_{theta_0} in a model with inaccessibles, for example L_{theta_0}. It does not give the ZFC theorem 'GCH + squares imply Statement' or 'V = L implies Statement'. The consequence 'ZFC does not refute it' is correct under (SC). See finding 1.
* **Use of L in section 3** — correct. Inaccessibles of M are inaccessible in L^M, and V_{theta_0} computed in L^M is L_{theta_0}, a model of ZFC + V = L. GCH and square_kappa hold there for all kappa < theta_0. The Lean `Square` is Jensen's principle (closed, unbounded, type at most kappa, coherent at limit points). The sequence (theta_n) need not lie in L^M, but one Lean theorem uses only finitely many universes, so this does no harm. Such an M exists by (SC), because a supercompact cardinal is a limit of inaccessibles.
* **Section 3, interpretation of Lean in ZFC with inaccessibles** — correct. I read the introduction of arXiv 2403.14064. It says that the consistency of Lean relative to ZFC with n inaccessibles was shown for Lean 3, and that nested inductive types and eta for structures are the changes that matter for the theory, so the old proof is not directly applicable. proof.md reports this fairly. Both rules hold in the set model: every element of a structure is the tuple of its projections, and nested types reduce to mutual ones. Each theorem uses finitely many universes, so the argument also works inside an ill-founded model.
* **4.1, phi(lambda) is first order and bounded** — correct. phi has only lambda as a variable; nu_n, W_n, K, B and P_lambda are defined from it. W_n = (nu_n)^+ is below beth_omega(lambda), and P_lambda has rank below eta. Up to isomorphism X can be taken as the cardinal beth_omega(lambda)^+, computed in the extension, which is still below eta since P_lambda is small. Nice names for ultrafilters on P_lambda(X) have rank below eta because eta is a limit cardinal. So phi(lambda) is a statement about V_eta. The text does not mention the names; see finding 3.
* **4.1, phi(Omega) is true in V0** — correct. Omega is regular, uncountable and a strong limit. P_Omega is Omega-directed closed, so by Laver Omega stays supercompact, in particular beth_omega(Omega)^+-supercompact. The fact is right, but the cited Lean theorem is not available at Omega; see finding 2.
* **4.1, existence of j, absoluteness, elementarity** — correct. Take j with M closed under |V_eta|-sequences. By induction on rank V_eta is a subset and an element of M, so V_eta^M = V_eta and the beth numbers up to eta agree. Hence phi(Omega) holds in M, where Omega < j(Omega). phi has no parameters, so elementarity gives lambda < Omega with phi(lambda) in V0.
* **4.1, the inaccessibles theta_n and their preservation** — correct. |P_lambda| < Omega and Omega is a limit of inaccessibles, so the theta_n exist below Omega. P_lambda has size < theta_0. In V, theta_0 is still inaccessible, so 2^lambda < theta_0. I checked in Lean that #(C.Cnd T) <= 2^#L. So both forcings are small and the theta_n stay inaccessible in V and W.
* **Ranks below theta_0** — correct. K, B, L and W_n are ordinals below beth_omega(lambda) < theta_0. Conditions, frames, names, the ultrafilters for hsc, C, P, G and H are obtained from them by finitely many power sets. So every application for lambda is inside V_{theta_0}. Only the application of `directed_closed` at Omega is not.
* **Hypotheses of Ground.lean and forces_isGen in V0 for lambda** — correct. phi(lambda) gives hL, h-omega and hLs, and hLi holds since L is a cardinal. The choice nu_0 = 2^{2^lambda}, nu_{n+1} = expn nu_n 5, #W_n = nu_n^+ matches ground_step exactly. #W_3 = #K = #B and #L <= #B give frames_nonempty. nu_n^+ is regular and > lambda, as exists_highCof_gt needs. row is injective. hy of forces_isGen is HighCof. For n >= 4 there is no embedding W_n into K, so Fr n is empty and the clauses are harmlessly vacuous there. The clauses for n <= 3, which are the ones used, are not vacuous.
* **4.2, fact (1), arithmetic of V, equivalent conditions** — correct. A <lambda-closed forcing adds no functions from sets of size < lambda into V0. So lambda stays regular and a strong limit, and each condition of V is equivalent to one of V0. The lifted name is well defined: equivalent conditions force the same value by monotonicity and functionality.
* **4.3, facts (2) and (3)** — correct. The relation defined in (2) is monotone, functional and dense by the forcing theorem, and the case S empty is treated. (3) is the usual density argument: conditions of D below r, together with those incompatible with r, form a dense set in M.
* **4.5, theorem_V in V: hypotheses, exact statement, not vacuous** — correct. SupercompactUpTo is the standard definition: a #L-complete ultrafilter, concentrating on sets of size < #L, fine and normal. bethOmega is the supremum of lambda, 2^lambda, and so on, computed in V, which is what P_lambda forces by phi(lambda). The displayed statement agrees with the file. The conclusion quantifies over p0 in C.Cnd T, which is nonempty; I checked in Lean that (empty set, all of L) is a condition.
* **5.1 and 5.2, cardinals that do not change** — correct. dense_decide has #S <= 2^#I, which is |S| <= 2^chi. `Val` together with density of names means that the conditions forcing s_i are dense below p, so f is in V. Hence mu, chi and P(mu) do not change, cof(mu) = omega persists, and the injection of K into P(lambda) persists.
* **5.4, hypotheses of not_statement and relations in W** — correct. hK, h-mu, hcof and h2 come from 5.2. hI and hIi hold because chi is still the cardinal mu^+ in W. Gamma is Option (ULift N), so e is the identity. Well-foundedness of L and I is absolute.
* **Lean project: axioms and compiled state** — correct. No compiled file is older than its source, and there is no sorry, axiom or native_decide in the files. theorem_V, statement_of_gch_of_square, relations, not_statement, dense_decide, limit_cardinal, exists_club, ground_step, ground_rows, forces_isGen, directed_closed, frames_nonempty and exists_highCof_gt depend only on propext, Classical.choice and Quot.sound.

## Findings

**12.1 (MINOR).** proof.md section 2, Theorem B, and section 3, 'Theorem B is one Lean theorem' (last sentence, 'So Statement holds in L'); the same in README.md lines 20-21

*Claim.* Theorem B is stated without a metamathematical hypothesis: GCH and squares imply Statement, it holds if V = L, 'So ZFC does not refute it'. By the rule of section 3, the Lean theorem gives this only for the sets of rank < theta_0 in a model with inaccessible cardinals. So what is proved is: if ZFC with infinitely many inaccessibles is consistent (which follows from (SC)), then ZFC + V = L + Statement is consistent. The implication as a theorem of ZFC, and consistency relative to ZFC alone, rest on positive.md, which section 1 says is not needed. The independence under (SC) is not affected.

*Suggested change.* Add to Theorem B in section 2: 'Literally, Lean proves this for V_theta, where theta = theta_0 is as in section 3. So, under (SC), Statement holds in a model L_theta of ZFC + V = L, and ZFC does not refute it. That GCH and the squares imply Statement in ZFC alone is proved in positive.md.' In section 3 write 'By (SC) there is a model M of ZFC with infinitely many inaccessible cardinals'. Put the same condition in README line 20.

**12.2 (NIT).** proof.md 4.1, proof of (0), first sentence: 'P_Omega is Omega-directed closed (`directed_closed`)'

*Claim.* Section 3 licenses Lean theorems only for sets of rank < theta_0, and 4.1 chooses all theta_n below Omega. P_Omega has rank at least Omega, and (SC) does not give an inaccessible cardinal above Omega. So the Lean theorem cannot be cited here, and the sentence 'the only hypothesis is (SC)' is not literally respected. The fact itself is trivial.

*Suggested change.* Replace the citation by the one-line proof: 'the union of a directed set of fewer than Omega conditions is a function, and its domain has size < Omega because Omega is regular'.

**12.3 (NIT).** proof.md 4.1, proof of (0): 'All quantifiers in phi(lambda) can be restricted to V_eta'

*Claim.* This is true, but the reason is missing. X is arbitrary in the definition, so it need not lie in V_eta, and the names for X and for the ultrafilters are not mentioned. The step also uses the equivalence between normal measures (phi, Laver) and elementary embeddings (j), which is not in the list of quoted facts in the introduction.

*Suggested change.* Add: 'It is enough to consider X = beth_omega(lambda)^+ (computed in the extension), and nice names for ultrafilters on P_lambda(X). Since |P_lambda| < beth_omega(lambda), these names, P_lambda and the ordinals W_n are in V_eta, and the forcing relation for them is definable in V_eta.' Add to the list in the introduction: 'the characterization of supercompactness by normal measures and by elementary embeddings'.

**12.4 (NIT).** proof.md 4.1, first sentence, with 4.2 and 5.1 ('let g / G be generic')

*Claim.* The generic filters exist if V0 is countable, and this is not said. The model from (SC) may also be ill-founded. This is harmless, since everything is done inside the model.

*Suggested change.* Write 'there is a countable model V0 (not necessarily well-founded; all arguments take place inside it)'.

**12.5 (NIT).** proof.md 5.1: 'let G be a subset of P generic over V'

*Claim.* The conclusions of theorem_V, dense_decide, limit_cardinal and exists_club all begin with 'for every condition p'. They would be empty if P were empty. P is nonempty, but neither the text nor Lean says so.

*Suggested change.* Add 'P is not empty: (empty set, lambda) is a condition'. In Lean this is a short theorem: s = empty, A = univ, and the element beta = T in the clause `ord`. I compiled it with the project.

## Not checked

* The fields of CohenExtension (4.4) and of MagidorExtension (5.3): I read them only to see which hypotheses they need.
* The proofs of the quoted theorems of Laver, Goedel and Jensen, and of Carneiro's thesis. For the thesis I read only what the introduction and section 6 of arXiv 2403.14064 say about it.
* Whether Statement and cardinalPartitionRel agree with the current file of Formal Conjectures, and whether they express the original question of Erdos, Hajnal and Rado.
* counterexample.md and positive.md. In particular I did not check that positive.md proves Theorem B in ZFC without inaccessible cardinals.
* A clean rebuild of the Lean project (not allowed). I compared file dates and ran two small test files against the existing compiled files.
* The internal Lean proofs, and whether CoherentSeq and Cnd are Magidor's original definitions. Only the proved properties are used.
