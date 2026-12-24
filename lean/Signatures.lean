import Enlace.Todos

/-! Inspect the five fully explicit types first, followed by the
specification and the types and axioms of every audited theorem. -/
section
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
#check @Erdos1167.Certificate.independence_of_zfc
#check @Erdos1167.Certificate.joint_relative_consistency
#check @Erdos1167.Certificate.positive_relative_consistency
#check @Erdos1167.Certificate.negative_relative_consistency
#check @Erdos1167.Certificate.positive_nonrefutability
end

#print Erdos1167.Statement
#print Combinatorics.cardinalPartitionRel
#print Erdos1167.FO.Q
#print Erdos1167.Certificate.SC
#print Erdos1167.Certificate.Measure.ultra
#print Erdos1167.Certificate.Measure.complete
#print Erdos1167.Certificate.Measure.small
#print Erdos1167.Certificate.Measure.fine
#print Erdos1167.Certificate.Measure.normal
#print Erdos1167.Certificate.Measure.onSet
#print Erdos1167.Certificate.Measure.global
#print OAI.PartitionConsistency.SetLanguage.ZF
#print OAI.PartitionConsistency.SetLanguage.AC
#print OAI.PartitionConsistency.Consistent
#print OAI.PartitionConsistency.Theory.at
#print OAI.PartitionConsistency.Derives
#print Puente.Counterexample
#print Puente.Triples
#print Puente.NoPairs

#check @Erdos1167.Certificate.independence_of_zfc
#print axioms Erdos1167.Certificate.independence_of_zfc
#check @Erdos1167.Certificate.joint_relative_consistency
#print axioms Erdos1167.Certificate.joint_relative_consistency
#check @Erdos1167.Certificate.positive_relative_consistency
#print axioms Erdos1167.Certificate.positive_relative_consistency
#check @Erdos1167.Certificate.negative_relative_consistency
#print axioms Erdos1167.Certificate.negative_relative_consistency
#check @Erdos1167.Certificate.positive_nonrefutability
#print axioms Erdos1167.Certificate.positive_nonrefutability
#check @Erdos1167.Certificate.positive_consistency
#print axioms Erdos1167.Certificate.positive_consistency
#check @Control1167.positive
#print axioms Control1167.positive
#check @Control1167.negative
#print axioms Control1167.negative
#check @Control1167.joint
#print axioms Control1167.joint
#check @Control1167.independence
#print axioms Control1167.independence
#check @Control1167.nonrefutation
#print axioms Control1167.nonrefutation
#check @Erdos1167.Certificate.assemble
#print axioms Erdos1167.Certificate.assemble
#check @Erdos1167.Certificate.consistent_iff_closed_of_ZF
#print axioms Erdos1167.Certificate.consistent_iff_closed_of_ZF
#check @Erdos1167.Certificate.zero_variables_insufficient
#print axioms Erdos1167.Certificate.zero_variables_insufficient
#check @Erdos1167.Certificate.Internal.sc_iff
#print axioms Erdos1167.Certificate.Internal.sc_iff
#check @Erdos1167.Certificate.Internal.zfc_iff
#print axioms Erdos1167.Certificate.Internal.zfc_iff
#check @Erdos1167.Certificate.Internal.q_iff
#print axioms Erdos1167.Certificate.Internal.q_iff
#check @Erdos1167.Certificate.Internal.supercompact_world
#print axioms Erdos1167.Certificate.Internal.supercompact_world
#check @Erdos1167.Certificate.Measure.faithful_SC
#print axioms Erdos1167.Certificate.Measure.faithful_SC
#check @Erdos1167.Certificate.Measure.supercompact_iff
#print axioms Erdos1167.Certificate.Measure.supercompact_iff
#check @Erdos1167.Certificate.Measure.local_iff
#print axioms Erdos1167.Certificate.Measure.local_iff
#check @Erdos1167.Certificate.Names.local_graph
#print axioms Erdos1167.Certificate.Names.local_graph
#check @Erdos1167.Certificate.Names.cohen_ordinary
#print axioms Erdos1167.Certificate.Names.cohen_ordinary
#check @Erdos1167.Certificate.Squares.jensen_of_hasSquare
#print axioms Erdos1167.Certificate.Squares.jensen_of_hasSquare
#check @Erdos1167.Certificate.Transfer.positive_interface
#print axioms Erdos1167.Certificate.Transfer.positive_interface
#check @Erdos1167.Certificate.Transfer.negative_interface
#print axioms Erdos1167.Certificate.Transfer.negative_interface
#check @Puente.Tables.local_graph
#print axioms Puente.Tables.local_graph
#check @Puente.Tables.onto
#print axioms Puente.Tables.onto
#check @Puente.Fragment.Form.truth
#print axioms Puente.Fragment.Form.truth
#check @Puente.Fragment.Form.simple_ordinary
#print axioms Puente.Fragment.Form.simple_ordinary
#check @Puente.Fragment.Form.closed_ordinary
#print axioms Puente.Fragment.Form.closed_ordinary
#check @Puente.Enlace.input
#print axioms Puente.Enlace.input
#check @Puente.Enlace.output
#print axioms Puente.Enlace.output
#check @Puente.Enlace.internalize_iff
#print axioms Puente.Enlace.internalize_iff
#check @InfinitaryCombinatorics.Jensen.Square.constructible
#print axioms InfinitaryCombinatorics.Jensen.Square.constructible
#check @YesMetaZFC.SetTheory.InnerModel.js_gch_l
#print axioms YesMetaZFC.SetTheory.InnerModel.js_gch_l
#check @Puente.Enlace.jensen_consistency
#print axioms Puente.Enlace.jensen_consistency
#check @Puente.Enlace.unconditional_jensen
#print axioms Puente.Enlace.unconditional_jensen
#check @Puente.Enlace.continuum
#print axioms Puente.Enlace.continuum
#check @Puente.Enlace.walks
#print axioms Puente.Enlace.walks
#check @Puente.Enlace.positive_of_nsu
#print axioms Puente.Enlace.positive_of_nsu
#check @Puente.Walk.nsu
#print axioms Puente.Walk.nsu
#check @Puente.Reading.faithful
#print axioms Puente.Reading.faithful
#check @Puente.internal_super
#print axioms Puente.internal_super
#check @Puente.Prepare.Schedule.Base.master_exists
#print axioms Puente.Prepare.Schedule.Base.master_exists
#check @Puente.Prepare.Schedule.Base.action
#print axioms Puente.Prepare.Schedule.Base.action
#check @Puente.Action.normal
#print axioms Puente.Action.normal
#check @Puente.Prepare.Schedule.Factor.normal
#print axioms Puente.Prepare.Schedule.Factor.normal
#check @Puente.Prepare.Schedule.Projects.upper_gen
#print axioms Puente.Prepare.Schedule.Projects.upper_gen
#check @Puente.Solovay.sch
#print axioms Puente.Solovay.sch
#check @Puente.PartialSC.witness
#print axioms Puente.PartialSC.witness
#check @Puente.Mag.coherent_sequence
#print axioms Puente.Mag.coherent_sequence
#check @Puente.Mag.Sequence.Name.pure
#print axioms Puente.Mag.Sequence.Name.pure
#check @Puente.Mag.Sequence.old
#print axioms Puente.Mag.Sequence.old
#check @Puente.Mag.Sequence.no_fold
#print axioms Puente.Mag.Sequence.no_fold
#check @Puente.Mag.Sequence.limit
#print axioms Puente.Mag.Sequence.limit
#check @Puente.Mag.Sequence.cof
#print axioms Puente.Mag.Sequence.cof
#check @Puente.Mag.Sequence.obstruction
#print axioms Puente.Mag.Sequence.obstruction
#check @Puente.Cohen.three
#print axioms Puente.Cohen.three
#check @Puente.Cohen.Layer.transfer
#print axioms Puente.Cohen.Layer.transfer
#check @Puente.Points.Window.Ready.extend
#print axioms Puente.Points.Window.Ready.extend
#check @Puente.Mag.Levels.triples_magidor
#print axioms Puente.Mag.Levels.triples_magidor
#check @Puente.counterexample
#print axioms Puente.counterexample
#check @Puente.Reading.reject_pairs
#print axioms Puente.Reading.reject_pairs
#check @Puente.Reading.accept_triples
#print axioms Puente.Reading.accept_triples
#check @Puente.Reading.failure
#print axioms Puente.Reading.failure
#check @Control1167.internal_preparation
#print axioms Control1167.internal_preparation
#check @Control1167.prepared_cohen
#print axioms Control1167.prepared_cohen
#check @Control1167.after_cohen
#print axioms Control1167.after_cohen
#check @Control1167.after_magidor
#print axioms Control1167.after_magidor
#check @Control1167.same_world
#print axioms Control1167.same_world
#check @Erdos1167.FO.faithful
#print axioms Erdos1167.FO.faithful
#check @Erdos1167.forced_PhiV
#print axioms Erdos1167.forced_PhiV
#check @Erdos1167.FO.exists_model
#print axioms Erdos1167.FO.exists_model
#check @Erdos1167.FO.not_provable
#print axioms Erdos1167.FO.not_provable
#check @Erdos1167.FO.consistent_not_Q
#print axioms Erdos1167.FO.consistent_not_Q
#check @Erdos1167.FO.not_refutable
#print axioms Erdos1167.FO.not_refutable
#check @Erdos1167.statement_of_gch_of_square
#print axioms Erdos1167.statement_of_gch_of_square
#check @Erdos1167.Textbook.statement_of_gch_of_jensen
#print axioms Erdos1167.Textbook.statement_of_gch_of_jensen
#check @Erdos1167.Textbook.not_refutable_of_jensen
#print axioms Erdos1167.Textbook.not_refutable_of_jensen
#check @Erdos1167.holds_of_generic
#print axioms Erdos1167.holds_of_generic
#check @Erdos1167.exists_name_of_table
#print axioms Erdos1167.exists_name_of_table
#check @Erdos1167.default_needed
#print axioms Erdos1167.default_needed
#check @Erdos1167.PhiV_holds_iff
#print axioms Erdos1167.PhiV_holds_iff
#check @Erdos1167.stepF_holds_iff
#print axioms Erdos1167.stepF_holds_iff
#check @Erdos1167.PhiW_holds_iff
#print axioms Erdos1167.PhiW_holds_iff
#check @Erdos1167.exists_forced_PhiW
#print axioms Erdos1167.exists_forced_PhiW
#check @Erdos1167.exists_forced_PhiW_full
#print axioms Erdos1167.exists_forced_PhiW_full
#check @Erdos1167.not_statement_of_holds
#print axioms Erdos1167.not_statement_of_holds
#check @Erdos1167.not_statement_of_generic
#print axioms Erdos1167.not_statement_of_generic
#check @Erdos1167.positive_relation_magidor
#print axioms Erdos1167.positive_relation_magidor
#check @Erdos1167.SupercompactUpTo.exists_mu
#print axioms Erdos1167.SupercompactUpTo.exists_mu
#check @Erdos1167.Textbook.denseIn_toAdd
#print axioms Erdos1167.Textbook.denseIn_toAdd
#check @Erdos1167.Textbook.forced_PhiV_add
#print axioms Erdos1167.Textbook.forced_PhiV_add
#check @Erdos1167.Textbook.supercompactUpTo_of_one
#print axioms Erdos1167.Textbook.supercompactUpTo_of_one
#check @Erdos1167.Textbook.square_of_jensen
#print axioms Erdos1167.Textbook.square_of_jensen
#check @Erdos1167.not_statement_without_two_colours
#print axioms Erdos1167.not_statement_without_two_colours
#check @Erdos1167.not_statement_with_small_target
#print axioms Erdos1167.not_statement_with_small_target
#check @Erdos1167.forced_unit_iff
#print axioms Erdos1167.forced_unit_iff
#check @Erdos1167.not_forced_both
#print axioms Erdos1167.not_forced_both
#check @Erdos1167.newF_not_holds
#print axioms Erdos1167.newF_not_holds
#check @Erdos1167.newF_forced
#print axioms Erdos1167.newF_forced
#check @Erdos1167.fr_four_empty
#print axioms Erdos1167.fr_four_empty
#check @Erdos1167.FO.Controls.realize_Q
#print axioms Erdos1167.FO.Controls.realize_Q
#check @Erdos1167.FO.Controls.realize_extensionality
#print axioms Erdos1167.FO.Controls.realize_extensionality
#check @Erdos1167.FO.Controls.realize_emptySet
#print axioms Erdos1167.FO.Controls.realize_emptySet
#check @Erdos1167.FO.Controls.realize_pairing
#print axioms Erdos1167.FO.Controls.realize_pairing
#check @Erdos1167.FO.Controls.realize_union
#print axioms Erdos1167.FO.Controls.realize_union
#check @Erdos1167.FO.Controls.realize_powerSet
#print axioms Erdos1167.FO.Controls.realize_powerSet
#check @Erdos1167.FO.Controls.realize_infinity
#print axioms Erdos1167.FO.Controls.realize_infinity
#check @Erdos1167.FO.Controls.realize_foundation
#print axioms Erdos1167.FO.Controls.realize_foundation
#check @Erdos1167.FO.Controls.realize_separation
#print axioms Erdos1167.FO.Controls.realize_separation
#check @Erdos1167.FO.Controls.realize_replacement
#print axioms Erdos1167.FO.Controls.realize_replacement
#check @Erdos1167.FO.Controls.realize_AC
#print axioms Erdos1167.FO.Controls.realize_AC
#check @Erdos1167.FO.Controls.derives_iff
#print axioms Erdos1167.FO.Controls.derives_iff
#check @Erdos1167.KnownCases.palette_or_quartet
#print axioms Erdos1167.KnownCases.palette_or_quartet
#check @Erdos1167.KnownCases.countable_target
#print axioms Erdos1167.KnownCases.countable_target
#check @Erdos1167.KnownCases.pairs_three_cases
#print axioms Erdos1167.KnownCases.pairs_three_cases
#check @Erdos1167.KnownCases.two_infinite_or_large
#print axioms Erdos1167.KnownCases.two_infinite_or_large
#check @Erdos1167.KnownCases.large_exponent
#print axioms Erdos1167.KnownCases.large_exponent
#check @Erdos1167.KnownCases.remaining_cases
#print axioms Erdos1167.KnownCases.remaining_cases
#check @Erdos1167.KnownCases.two_pow_lt_of_arrow
#print axioms Erdos1167.KnownCases.two_pow_lt_of_arrow
#check @Erdos1167.KnownCases.counterexample_shape
#print axioms Erdos1167.KnownCases.counterexample_shape
#check @Erdos1167.KnownCases.cof_gt_of_arrow
#print axioms Erdos1167.KnownCases.cof_gt_of_arrow
#check @Erdos1167.KnownCases.shape_of_holds
#print axioms Erdos1167.KnownCases.shape_of_holds
#check @Erdos1167.KnownCases.statement_of_gch_of_weak_square
#print axioms Erdos1167.KnownCases.statement_of_gch_of_weak_square
#check @Erdos1167.CoherentSeq.dense_decide
#print axioms Erdos1167.CoherentSeq.dense_decide
#check @Erdos1167.CoherentSeq.exists_club
#print axioms Erdos1167.CoherentSeq.exists_club
