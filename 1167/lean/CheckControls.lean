import Erdos1167
import Transfer.Main
import Transfer.Literal
import Transfer.Sanity
import Transfer.KnownCases
import FirstOrder.Final
import FirstOrder.Controls
import FirstOrder.Textbook

/-!
# Intermediate theorems and controls

Run `lake env lean CheckControls.lean` after `lake build`. The main theorems are in `Check.lean`. This file prints the statements and the axioms of the other theorems that the paper
refers to, and of some more intermediate theorems and controls. Expected: every axiom list is a part of `[propext, Classical.choice, Quot.sound]`.
-/

open Erdos1167

/-! ### The language `Fm`: truth lemma, dense sets, filters -/
#check @Fm.truth
#print axioms Fm.truth
#check @Fm.dense_sets
#print axioms Fm.dense_sets
#check @Fm.forced_of_dense
#print axioms Fm.forced_of_dense
#check @Fm.exists_filter
#print axioms Fm.exists_filter

/-! ### Names for the functions of an extension -/
#check @exists_name_of_table
#print axioms exists_name_of_table
#check @default_needed
#print axioms default_needed

/-! ### The clauses of `PhiV`: what the Cohen conditions decide and force -/
#check @closed_decide
#print axioms closed_decide
#check @frc_genF
#print axioms frc_genF
#check @frc_stepF
#print axioms frc_stepF

/-! ### From `PhiV` to `PhiW`: what is used in the first extension -/
#check @cohenClass_of_holds
#print axioms cohenClass_of_holds
#check @frc_smallF
#print axioms frc_smallF
#check @frc_negF
#print axioms frc_negF
#check @frc_posF
#print axioms frc_posF
#check @forced_PhiW
#print axioms forced_PhiW
#check @exists_forced_PhiW
#print axioms exists_forced_PhiW
#check @exists_forced_PhiW_full
#print axioms exists_forced_PhiW_full

/-! ### Magidor's forcing: decision of names, the positive relation, the cardinal `μ` -/
#check @CoherentSeq.dense_decide
#print axioms CoherentSeq.dense_decide
#check @CoherentSeq.exists_club
#print axioms CoherentSeq.exists_club
#check @positive_relation_magidor
#print axioms positive_relation_magidor
#check @SupercompactUpTo.exists_mu
#print axioms SupercompactUpTo.exists_mu

/-! ### From `PhiW` to the failure of the statement -/
#check @not_statement_of_holds
#print axioms not_statement_of_holds
#check @not_statement_of_generic
#print axioms not_statement_of_generic
#check @ground_theorems
#print axioms ground_theorems

/-! ### The first-order side: every condition forces `Q.neg`, and what follows for ZFC -/
#check @FO.forced_topped
#print axioms FO.forced_topped
#check @FO.forces_neg_Q
#print axioms FO.forces_neg_Q
#check @FO.not_arrow
#print axioms FO.not_arrow
#check @FO.arrow_power
#print axioms FO.arrow_power
#check @FO.forces_not_Q
#print axioms FO.forces_not_Q
#check @FO.consistent_of_forced
#print axioms FO.consistent_of_forced

/-! ### Controls: the formulas in plain words (each of these holds by definition) -/
#check @PhiV_holds_iff
#print axioms PhiV_holds_iff
#check @stepF_holds_iff
#print axioms stepF_holds_iff
#check @PhiW_holds_iff
#print axioms PhiW_holds_iff

/-! ### Controls: `Q` and the axioms of ZFC in an arbitrary structure -/
#check @FO.Controls.realize_Q
#print axioms FO.Controls.realize_Q
#check @FO.Controls.realize_extensionality
#print axioms FO.Controls.realize_extensionality
#check @FO.Controls.realize_emptySet
#print axioms FO.Controls.realize_emptySet
#check @FO.Controls.realize_pairing
#print axioms FO.Controls.realize_pairing
#check @FO.Controls.realize_union
#print axioms FO.Controls.realize_union
#check @FO.Controls.realize_powerSet
#print axioms FO.Controls.realize_powerSet
#check @FO.Controls.realize_infinity
#print axioms FO.Controls.realize_infinity
#check @FO.Controls.realize_foundation
#print axioms FO.Controls.realize_foundation
#check @FO.Controls.realize_separation
#print axioms FO.Controls.realize_separation
#check @FO.Controls.realize_replacement
#print axioms FO.Controls.realize_replacement
#check @FO.Controls.realize_AC
#print axioms FO.Controls.realize_AC

/-! ### Controls: the calculus is sound and complete; the first half of `CohenSupercompact` is forced -/
#check @FO.Controls.derives_iff
#print axioms FO.Controls.derives_iff
#check @FO.Controls.forced_in_V₀
#print axioms FO.Controls.forced_in_V₀

/-! ### Controls: the forcing relation is not trivial -/
#check @forced_unit_iff
#print axioms forced_unit_iff
#check @not_forced_both
#print axioms not_forced_both
#check @newF_not_holds
#print axioms newF_not_holds
#check @newF_forced
#print axioms newF_forced
#check @fr_four_empty
#print axioms fr_four_empty

/-! ### Controls: the statement without one of its two side conditions is false -/
#check @not_statement_without_two_colours
#print axioms not_statement_without_two_colours
#check @not_statement_with_small_target
#print axioms not_statement_with_small_target

/-! ### Known cases: theorems without GCH, squares or large cardinals -/
#check @KnownCases.large_exponent
#print axioms KnownCases.large_exponent
#check @KnownCases.palette_or_quartet
#print axioms KnownCases.palette_or_quartet
#check @KnownCases.countable_target
#print axioms KnownCases.countable_target
#check @KnownCases.pairs_three_cases
#print axioms KnownCases.pairs_three_cases
#check @KnownCases.two_infinite_or_large
#print axioms KnownCases.two_infinite_or_large

/-! ### Known cases: what a counterexample must look like -/
#check @KnownCases.remaining_cases
#print axioms KnownCases.remaining_cases
#check @KnownCases.two_pow_lt_of_arrow
#print axioms KnownCases.two_pow_lt_of_arrow
#check @KnownCases.cof_gt_of_arrow
#print axioms KnownCases.cof_gt_of_arrow
#check @KnownCases.counterexample_shape
#print axioms KnownCases.counterexample_shape
#check @KnownCases.shape_of_holds
#print axioms KnownCases.shape_of_holds

/-! ### The positive side with fewer square principles -/
#check @KnownCases.statement_of_gch_of_weak_square
#print axioms KnownCases.statement_of_gch_of_weak_square

/-! ### Comparison with textbooks: Cohen conditions as partial functions -/
#check @Textbook.denseIn_toAdd
#print axioms Textbook.denseIn_toAdd
#check @Textbook.forced_PhiV_add
#print axioms Textbook.forced_PhiV_add

/-! ### Comparison with textbooks: one normal fine measure is enough for `SupercompactUpTo` -/
#check @Textbook.NormalFine.of_embedding
#print axioms Textbook.NormalFine.of_embedding
#check @Textbook.supercompactUpTo_of_one
#print axioms Textbook.supercompactUpTo_of_one

/-! ### The positive side with the square principle for well-orders -/
#check @statement_of_gch_of_square
#print axioms statement_of_gch_of_square
#check @FO.not_refutable
#print axioms FO.not_refutable

/-! ### Comparison with textbooks: Jensen's `□_κ` with ordinals -/
#check @Textbook.square_of_jensen
#print axioms Textbook.square_of_jensen
#check @Textbook.statement_of_gch_of_jensen
#print axioms Textbook.statement_of_gch_of_jensen
#check @Textbook.not_refutable_of_jensen
#print axioms Textbook.not_refutable_of_jensen
