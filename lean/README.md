# The Lean development

Lean 4.34.1 and Mathlib v4.34.1. No `sorry`; no axioms except `propext`, `Classical.choice`, `Quot.sound`. About 15,800 lines, and 7,100 lines from other projects in `vendor/`.

## What is proved

Theorems 2.1–2.4 of the paper are restated in [`Check.lean`](Check.lean), with all hypotheses, so this file can be read without the rest. The other theorems that the paper names are printed by [`CheckControls.lean`](CheckControls.lean), except `holds_of_generic`, which is printed by `Check.lean`.

| Theorem of the paper | Lean | File |
|---|---|---|
| 2.1. The sentence `Q` expresses the statement of Formal Conjectures | `FO.faithful` | [`FirstOrder/Final.lean`](FirstOrder/Final.lean) |
| 2.2. Every condition of the Cohen forcing forces `PhiV` | `forced_PhiV` | [`Transfer/Cohen.lean`](Transfer/Cohen.lean) |
| 2.3. `CohenSupercompact` gives a countable model of ZFC in which `Q` is false | `FO.exists_model`, `FO.not_provable`, `FO.consistent_not_Q` | [`FirstOrder/Final.lean`](FirstOrder/Final.lean) |
| 2.4. GCH and Jensen's `□_κ` for singular `κ` give the statement, and ZFC does not refute `Q` | `Textbook.statement_of_gch_of_jensen`, `Textbook.not_refutable_of_jensen` | [`FirstOrder/Textbook.lean`](FirstOrder/Textbook.lean) |

All names are in the namespace `Erdos1167`. [`../checker/roots.txt`](../checker/roots.txt) lists these and all other theorems to which the paper refers.

**Not in Lean:** that `CohenSupercompact` is true in some generic extension of a model with a supercompact cardinal (paper, Section 3; it uses the forcing theorem and Laver's theorem); that GCH and `□_κ` hold in
Gödel's `L`; and the interpretation of Lean in models of set theory (paper, Appendix A).

## What has to be read by a person

Lean checks the proofs. It does not check that the definitions mean what the paper says. These are the definitions that occur in the four theorems above:

| Definition | File | Meaning |
|---|---|---|
| `Combinatorics.cardinalPartitionRel`, `Statement` | [`Erdos1167/Partition.lean`](Erdos1167/Partition.lean) | the partition relation, and the statement of the problem; copied from Formal Conjectures |
| `FO.Q` | [`FirstOrder/Sentence.lean`](FirstOrder/Sentence.lean) | the statement as a sentence with `∈` and `=` |
| `SetLanguage.ZF`, `SetLanguage.AC` | [`vendor/…/SetLanguage.lean`](vendor/OAI/SetTheory/PartitionConsistency/Logic/SetLanguage.lean) | the axioms of ZFC, with both schemas |
| `Realize`, `Derives`, `Consistent` | [`vendor/…/Proofs.lean`](vendor/OAI/SetTheory/PartitionConsistency/Logic/Proofs.lean) | truth in a structure; a calculus of natural deduction; no contradiction is derivable |
| `PName`, `PName.Val`, `Cond` | [`Erdos1167/Basic.lean`](Erdos1167/Basic.lean) | a name for an element of a set; "`p` forces that the value is `s`"; Cohen conditions |
| `Fm`, `forced`, `Closed.Forced`, `Closed.Holds` | [`Transfer/Forcing.lean`](Transfer/Forcing.lean) | the simple formulas and their forcing relation; "every condition forces `Φ`"; "`Φ` is true" |
| `Systems`, `phiV` with `limF`, `genF`, `extF`, `capF`, …; `SamePos` | [`Transfer/Cohen.lean`](Transfer/Cohen.lean); [`Basic.lean`](Erdos1167/Basic.lean) | the formula `Φ_V` and its data |
| `cohenW`, `nu`, `expn`; `frameSystems`, `frames`, `IsFrame`, `pull` | [`Transfer/Cohen.lean`](Transfer/Cohen.lean), [`Basic.lean`](Erdos1167/Basic.lean), [`Ground.lean`](Erdos1167/Ground.lean), [`HighCof.lean`](Erdos1167/HighCof.lean) | the sets and the data for which 2.2 says that `Φ_V` is forced |
| `SupercompactUpTo`, `bethOmega`, `FO.CohenSupercompact` | [`Supercompact.lean`](Erdos1167/Supercompact.lean), [`Solovay.lean`](Erdos1167/Solovay.lean), [`Final.lean`](FirstOrder/Final.lean) | normal fine measures on all sets up to a given size; `ℶ_ω(λ)`; the hypothesis of 2.3 |
| `GCH`, `Singular`, `Textbook.JensenSquare` | [`Stepping.lean`](Erdos1167/Stepping.lean), [`Textbook.lean`](FirstOrder/Textbook.lean) | the hypotheses of 2.4 |

There are theorems that help to read them. `FO.Controls.realize_Q` and `realize_extensionality`, …, `realize_AC` ([`Controls.lean`](FirstOrder/Controls.lean)) say what `Q` and the axioms mean in an arbitrary structure;
`FO.Controls.derives_iff` says that the calculus is sound and complete; `PhiV_holds_iff` ([`Transfer/Main.lean`](Transfer/Main.lean)) writes out what it means that `Φ_V` is true. For the paper it matters which atoms and
quantifiers occur in `phiV`; see the list in Section 3.2. `Cond`, `cohenW`, `nu` and `expn` have to be compared with the definition of `P_λ` and
`B_λ` in Section 2.3, since Lemma 3.4 is about the same forcing. `frameSystems`, `frames`, `IsFrame` and `pull` are of less importance: the paper uses only that they define some data `D` for which 2.2 is true.

Everything else (coherent sequences, Magidor's forcing, `PhiW`, …) occurs only inside the proofs. An error in such a definition could not make one of the four theorems false.

## Files with commands

Run them in this folder after `lake build`, for example `lake env lean Check.lean`. [`../verify.sh`](../verify.sh) runs all of them.

| File | What it does |
|---|---|
| [`Check.lean`](Check.lean) | restates the main theorems, proves them by a reference to the library, prints their axioms |
| [`CheckControls.lean`](CheckControls.lean) | prints the statements and the axioms of the intermediate theorems and of the controls |
| [`AxiomAudit.lean`](AxiomAudit.lean) | collects the axioms of every declaration of the project and of `vendor/`; fails if there is one that is not allowed |
| [`Dependencies.lean`](Dependencies.lean) | lists what kinds of declarations the theorems depend on, and checks the form of the inductive types; used in Appendix A of the paper |

## Modules

**`Erdos1167/`: the combinatorics**

| Module | Content |
|---|---|
| `Partition` | the statement; arrows for cardinals |
| `Basic` | names, conditions, generic systems ("frames"), captured functions |
| `ErdosRado`, `HighCof` | the Erdős–Rado theorem; points of large cofinality |
| `Frames`, `Ground` | Cohen forcing: the systems are generic, and names of functions are captured after thinning out |
| `Supercompact` | proper complete filters extend to complete ultrafilters; coherent sequences of normal ultrafilters exist |
| `Solovay` | below `λ` there is `μ` with `cf μ = ω`, `2^ω < μ` and `2^μ = μ⁺` |
| `Typical` | converging ultrafilters and typical points |
| `Coherent`, `Magidor`, `MagidorIndex`, `MagidorPure`, `MagidorInstance` | Magidor's forcing: conditions, the generic sequence, pure decision, no new short sequences |
| `Names`, `Levels`, `Clusters`, `Positive`, `MainV` | the positive relation `2^λ → (λ, 4, 4, …)³` in the extension |
| `LastModel` | the number of conditions; `λ` remains a limit cardinal; the generic sequence is cofinal |
| `Pairs` | the negative relation `λ ↛ (λ, 3, 3, …)²`, from a colouring of the pairs of `μ⁺` |
| `Stepping`, `PairTools1`, `PairTools2`, `Delta`, `StepSimple`, `StepUpA`, `StepUpB` | for the positive side: GCH, squares, and the classical theorems on stepping up |
| `Cases`, `SquareCase`, `MainB` | the statement follows from GCH and `□_κ` for singular `κ` |

**`Transfer/`: forced statements**

| Module | Content |
|---|---|
| `Forcing` | simple formulas, their forcing relation, truth lemma |
| `Cohen` | the formula `Φ_V`; the Cohen forcing forces it; what follows from it |
| `Magidor` | the formula `Φ_W`; Magidor's forcing forces it; it contradicts the statement |
| `Main` | the formulas in plain words; names from tables of decided values |
| `Literal` | the statement is false without `2 ≤ γ`, and also without `r < κ α` |
| `Sanity` | the forcing relation is not trivial: examples |
| `KnownCases` | cases of the statement that are theorems of ZFC; what every counterexample must look like |

**`FirstOrder/`: provability in ZFC**

| Module | Content |
|---|---|
| `Sentence`, `Reading` | the sentence `Q`; it means `Statement` |
| `Tools`, `Forced`, `NotQ`, `Pull` | in the universe of names every condition forces the negation of `Q` |
| `Final` | the theorems 2.1 and 2.3 |
| `Textbook` | Cohen conditions as partial functions; one measure is enough; Jensen's principle with ordinals; theorem 2.4 |
| `Controls` | `Q`, the axioms and the calculus in plain words |

**`vendor/`** contains first-order logic, the axioms of ZFC, and the theory of names over the universe of sets, from two other projects and, for two files, from the author's development for Erdős Problem 1176; see [`vendor/NOTICE`](vendor/NOTICE).
