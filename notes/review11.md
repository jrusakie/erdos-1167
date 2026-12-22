# Review 11: metamathematics, citations, novelty, and the public claims

Independent AI referee (Claude Opus 5.6), 22 December 2026, on commit `32dc538`. Read: `proof.md`, `README.md`, `lean/README.md`,
`COMPROBACIONES.md`, `RESEARCH.md`, the CI workflow, the draft of the second submission, the introductions of `counterexample.md` and
`positive.md`, and the Lean files that contain the definitions and the final theorems. Not read: reviews 8-10, the other drafts.

## Verdict

No FATAL and no SERIOUS finding on this front. The logic "Lean theorem about `Type 0` → true in the model → ZFC does not prove / does not
refute" is sound under hypothesis (H) of `proof.md`. The defects are in what the texts say about it:

1. the title and the README announce the hypothesis "supercompact cardinals are consistent", but the machine-checked route needs the
   strictly stronger (H), and the only file that gives the weaker hypothesis is declared "not needed";
2. for Theorem B the text never says in which model Lean is applied, nor under which hypothesis;
3. the soundness theorem that is cited is about Lean 3, and its author says that it does not apply directly to Lean 4;
4. at this commit no report in `notes/` is about the new sections 4 and 5, although section 9 says so;
5. two or three factual slips (versions, the list of what is not in Lean).

All of them are repaired by wording. I found no earlier result that decides the implication.

## 1. Metamathematics

**What is needed.** Carneiro's Theorem 6.7 interprets `Sort (n+1)` = `Type n` as `V_{κ_n}`, and a given proof needs only finitely many
inaccessible `κ_n`. So for a Lean theorem about `Type 0` that is applied in a model `M`, one needs in `M` inaccessibles
`θ_0 < … < θ_k`, with all the objects (`λ`, `K`, `B`, the forcing, the names) of rank `< θ_0`.

**V₀, V, W: correct.** The Laver preparation has size `λ`, `Cond B λ` has size `|K|^{<λ} < θ_0`, and Magidor's forcing has size
`≤ 2^λ`. All are smaller than `θ_0`, so every `θ_n` stays inaccessible. `¬ Statement` in `V_{θ_0}` of `W` gives `¬ Statement` in `W`,
because a counterexample and its power sets lie in `V_{θ_0}`. Finitely many inaccessibles would do instead of infinitely many.

**F1 (MINOR). The announced hypothesis is not the one of the checked route.** (H) proves Con(ZFC + supercompact), since `V_{θ_0}` is a
model of that theory. By Gödel's second theorem (H) is therefore strictly stronger. Section 3 of `proof.md` does say that
`counterexample.md` uses only a supercompact cardinal. But then this file, which is not formalized, IS needed for the title, for
Theorem A as stated in section 2, and for the last sentence of "The answer" in the README; and `proof.md` (line 13), the README and
`counterexample.md` say that it is not needed to check the result.
*Repair by wording:* see the list of corrections, C1.
*Repair by mathematics (optional; it removes the problem):* Lean uses `Supercompact L` only for three sets `X`: `L ⊕ Set L` (size `2^λ`),
a set of size `(ℶ_ω(λ))⁺` (Solovay), and a filter on `K` (size `≤ 2^{|K|}`). So `(ℶ_ω(λ))⁺`-supercompactness is enough. Let `κ` be
supercompact and Laver-indestructible. The property "`λ` is `(ℶ_ω(λ))⁺`-supercompact after adding `ℶ_17(λ)⁺` Cohen subsets" holds for
`κ`, hence by reflection for unboundedly many `λ < κ`; and `κ` is a limit of inaccessibles. So such a `λ` has its `θ_n` below `κ`, and
Con(ZFC + supercompact) is enough for the Lean route too. This needs a bounded version of `Supercompact` in the Lean statements.

**F2 (MINOR). Theorem B: model and hypothesis are missing.** "`Statement` holds if `V = L`. So ZFC does not refute it" is derived from a
Lean theorem, so it also needs inaccessible cardinals, now in `L`. The sentence "all models below have such cardinals: forcing notions of
size `< θ_0` do not destroy them" does not cover `L`. Moreover Lean gives `Statement` only for sets of rank `< θ_0`; this is not
"`Statement` holds in `L`". The correct argument is one line: inaccessibles are inaccessible in `L`, so under (H) `L_{θ_0}` is a model of
ZFC + `V = L` + `Statement`. The exact hypotheses of the two halves are:

| Claim | By Lean and `proof.md` | By the prose proofs |
|---|---|---|
| ZFC does not prove `Statement` | (H) | Con(ZFC + a supercompact cardinal), `counterexample.md` |
| ZFC does not refute `Statement` | Con(ZFC + n inaccessibles), all n; follows from (H) | Con(ZFC), `positive.md` |

**F3 (MINOR). The soundness theorem is quoted for the wrong system.** The thesis of 2019 treats Lean 3. In *Lean4Lean*
([arXiv 2403.14064](https://arxiv.org/abs/2403.14064), v2 and v3, introduction) the same author writes that nested inductive types and η for
structures "significantly impact the theory, and as a result the soundness proof from [6] is no longer directly applicable", and refers
to Ullrich's dissertation (2023) for some of the changes. The project uses Lean 4.34.1. The result is commonly used for Lean 4 too, for example by Bresolin-Mamino
([arXiv 2610.30433](https://arxiv.org/abs/2610.30433), October 2026), but the text should say what is quoted and what is assumed.

**NIT 1.** Lean's `Cond` has a total function `val : B → Prop` of which only the part on `dom` matters. So the type `Cond B #L`
evaluated in `V` is larger than in `V₀`, and `Fd` in the field `step` must be a name over the larger preorder. One line repairs this (C5).

**NIT 2.** Lines 9-10 of `proof.md` say "They use only: …". The forcing theorem (used in (2)) and the preservation of the `θ_n` by small forcing are missing in that list.

## 2. Citations

How it was checked is said in each row ("web": bibliographic data and content as reported by later papers):

| Citation | Result |
|---|---|
| Laver 1978, Israel J. Math. 29, 385-388 | web; correct, and it says exactly what 4.1 needs |
| Magidor 1978, Fund. Math. 99, 61-71 | web; correct; nothing is quoted from it, the forcing is developed in Lean |
| Solovay 1974 (SCH above a strongly compact cardinal) | web; correct; proved in Lean (`exists_mu`), not quoted |
| Jensen 1972, Theorem 5.2 | read: "Assume V = L. Let κ be any infinite cardinal. Then □_κ". Includes singular `κ`; Lean's `Square` follows from it |
| EHMR84: 20.2 (p. 110), 19.8 (p. 109), 24.1 (p. 132), 25.1 (p. 138), 25.7 and the question (p. 144), p. 233, Exception 3 (p. 260) | read in the scan; labels, pages and contents correct. The relations (3), (4), (6) named in `Stepping.lean` are right, also `m = 8` for `r = 4` |
| The question on p. 144 | read correctly: in `W`, `κ = λ`, `ρ = ω` is a counterexample |
| Erdős-Hajnal-Rado 1965 | two quotes read in the scan; correct |
| Dobrinen-Shelah, arXiv 2209.11226 | read: Cohen(κ,λ), then Prikry forcing; no ordinary partition relation for triples. Described correctly |
| Carneiro 2019 | read: Theorem 6.7 and Corollary 6.8; see F3 |
| Formal Conjectures `erdos_1167`, `cardinalPartitionRel` | the Lean copies agree with the current files word for word |

## 3. Novelty

Searches: web (6 queries), arXiv (8 queries), zbMATH (4 queries): stepping up/down, negative stepping-up, triples at singular cardinals,
supercompact or Magidor or Prikry with partition relations, "1167". **No earlier result decides the implication or contains Theorem A or B.**
Closest items:

* Zenodo [24715695](https://zenodo.org/records/24715695), [24731328](https://zenodo.org/records/24731328): partial positive cases (in `RESEARCH.md`).
* [arXiv 2502.16625](https://arxiv.org/abs/2502.16625) (Garti-Hayut-Shelah): pairs at `λ⁺`, a different question (in `RESEARCH.md`).
* [jig.so/p/214](https://jig.so/p/214): #1167 is open there; only the one-colour case is recorded (not in `RESEARCH.md`).
* **Not in `RESEARCH.md`:** D. de Graaf, [slides](https://mathematics.hamburg/spag/ml/MLSeminar/Slides/20210527_deGraaf.pdf) of 27 May 2021, slide 19,
  "Converse Positive Step-Up Lemma unprovable": with `2^{ℵ_0} = ℵ_2`, `2^{ℵ_1} = 2^{ℵ_2} = ℵ_3` one has `ℵ_2 ↛ (ℵ_1)²_2` and
  `(2^{<ℵ_2})⁺ = ℵ_4 → (ℵ_1+1)³_2`. Here the base is `(2^{<κ})⁺` and not `2^κ`, and the target is regular (where #1167 is known to be true).
  So it does not touch the claim, but an honest history should mention this cheap independence of the neighbouring converse.

## 4. Factual claims

Confirmed: `lake env lean Check.lean` runs without error and prints 12 axiom lines, each `[propext, Classical.choice, Quot.sound]`; no
`sorry`, `axiom`, `native_decide`; 12,253 lines in the library; the import closure of `MainB` has 5,950 lines (5,023 not shared), that of `TheoremA`
7,230; every theorem name in `proof.md` and in the table of the draft exists (for those restated in `Check.lean` I also compared the statement with the text); Lean 4.34.1 and the Mathlib tag v4.34.1 agree
with the manifest; the inputs used in the CI workflow exist. 32 page quotes of `COMPROBACIONES.md` are on the stated PDF pages, and its 7 programs print
what the table says. The verdict of ce3qa3 (UNVERIFIED, one seat, no error reported, the list of unchecked items) is described correctly.

False, outdated or incomplete:

* **F4 (MINOR).** `proof.md` section 9: "The steps marked [text] were read by independent AI referees; their reports are in `notes/`". Reviews 1-7 are
  older than the present sections 4 and 5 (commit `ad1e005`). The sentence becomes true only when reviews of these sections are published.
* **F5 (MINOR).** "What is not in Lean are the two passages" (README; similarly `COMPROBACIONES.md` section 6 and the draft, "What is left for a referee is short").
  Also not in Lean: Laver's theorem, the theorems of Gödel and Jensen, and the step from Lean to models of ZFC. (`proof.md`, line 10, lists all four correctly.)
* **F6 (MINOR).** `lean/README.md`: "(the versions of Formal Conjectures)", and the comment in `lakefile.toml`. Formal Conjectures used v4.34.1 from 14 to
  21 December 2026. The commit `e67fd72` that `Partition.lean` quotes is itself the upgrade to v4.36.0.
* **NIT 3.** `lean/README.md`, definitions to read: `PName.Val`, `Cond.Dec`, `IsLimPt`, `Colour` and `frames` are missing. On the other hand
  `CoherentSeq`, `Adm` and `Cnd` need not be trusted: sections 4-5 use of `C.Cnd ⊤` only that it is a preorder with the proved properties.
* **NIT 4.** `Stepping.lean` does not contain (K4); it is in `Cases.lean`.
* **NIT 5.** "(H)" is the large cardinal hypothesis in `proof.md` and a conjecture of 1965 in `positive.md`.

## 5. Exact corrections

* **C1.** `proof.md` line 13: "They are not needed to check the result under hypothesis (H) of section 3. To weaken (H) to 'a supercompact cardinal is
  consistent', as in the title, `counterexample.md` is needed; it is not formalized." The same in the README ("Other files") and in `counterexample.md`.
* **C2.** `proof.md` section 3, after (H): "For Theorem B let `M` be a model as in (H). The `θ_n` are inaccessible in `L^M`, so the Lean theorem can be applied in
  `L^M`, and `L_{θ_0}` is a model of ZFC + `Statement`. (By the ordinary proof in `positive.md`, Con(ZFC) is enough.)"
* **C3.** Same place: "Carneiro's proof is for Lean 3. Lean 4 adds nested inductive types and η for structures; see the introduction of his *Lean4Lean*
  (arXiv 2403.14064). We use the corresponding statement for Lean 4."
* **C4.** `proof.md` section 9: name the reports that are about sections 4 and 5, and say that reviews 1-7 are about the earlier prose proofs.
* **C5.** `proof.md` 4.4: "In `V` the type `Cond B #L` has more elements, because `val` is a total function. For `q` in it let `q̄` be the condition with the
  same domain and with `val` false outside it. By (1) `q̄ ∈ V₀`, and `q ≤ q̄ ≤ q`. A name `c` of `V₀` is extended by: `q` forces `s` if `q̄` does."
* **C6.** README: "Not in Lean: the two passages …, the theorems of Laver, Gödel and Jensen, and the interpretation of Lean in ZFC."
* **C7.** `lean/README.md`: "Lean 4.34.1 and Mathlib v4.34.1. The statement is copied from Formal Conjectures, commit `e67fd72` (which uses v4.36.0)."

## 6. Not checked

The proofs in Lean beyond their statements and axioms; the fields of the two structures one by one (I read sections 4 and 5 only for the metamathematics); the
proofs in `counterexample.md` and `positive.md`; `zfc-results.md` beyond page quotes; a rebuild from scratch, and the CI run (these commits are not on GitHub yet);
paywalled databases (MathSciNet, Google Scholar directly); erdosproblems.com, which excludes AI agents. The optional reflection argument in F1 is a sketch.
