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
#check @Erdos1167.Certificate.Finite.independence
#check @Erdos1167.Certificate.Finite.joint
#check @Erdos1167.Certificate.Finite.negative
#check @Erdos1167.Certificate.Finite.no_gch
#check @Erdos1167.Certificate.Finite.retained
#check @Erdos1167.Certificate.Finite.not_forced
#check @Erdos1167.Certificate.Local.negative
#check @Erdos1167.Certificate.Local.joint
#check @Erdos1167.Certificate.Local.independence
end

#print Erdos1167.Statement
#print Combinatorics.cardinalPartitionRel
#print Erdos1167.FO.Q
#print Erdos1167.Certificate.SC
#print Erdos1167.Certificate.Local.Hyp
#print Erdos1167.Certificate.Local.limitAt
#print Erdos1167.Certificate.Local.oneMeasure
#print Erdos1167.Certificate.Finite.layers
#print Erdos1167.Certificate.Finite.Degree
#print Erdos1167.Certificate.Finite.height
#print Puente.PartialSC
#print Puente.Supports
#print Puente.Bounded.Finite.Profile
#print Puente.Bounded.Above
#print Puente.Bounded.next
#print Puente.Bounded.Finite.Stock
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
#check @Erdos1167.Certificate.Finite.independence
#print axioms Erdos1167.Certificate.Finite.independence
#check @Erdos1167.Certificate.Finite.joint
#print axioms Erdos1167.Certificate.Finite.joint
#check @Erdos1167.Certificate.Finite.negative
#print axioms Erdos1167.Certificate.Finite.negative
#check @Erdos1167.Certificate.Finite.no_gch
#print axioms Erdos1167.Certificate.Finite.no_gch
#check @Erdos1167.Certificate.Finite.retained
#print axioms Erdos1167.Certificate.Finite.retained
#check @Erdos1167.Certificate.Finite.not_forced
#print axioms Erdos1167.Certificate.Finite.not_forced
#check @Erdos1167.Certificate.Finite.profile
#print axioms Erdos1167.Certificate.Finite.profile
#check @Erdos1167.Certificate.Finite.profile_high
#print axioms Erdos1167.Certificate.Finite.profile_high
#check @Erdos1167.Certificate.Finite.from_supercompact
#print axioms Erdos1167.Certificate.Finite.from_supercompact
#check @Erdos1167.Certificate.Finite.from_limit
#print axioms Erdos1167.Certificate.Finite.from_limit
#check @Erdos1167.Certificate.Finite.layers_iff
#print axioms Erdos1167.Certificate.Finite.layers_iff
#check @Erdos1167.Certificate.Finite.read
#print axioms Erdos1167.Certificate.Finite.read
#check @Erdos1167.Certificate.Finite.faithful
#print axioms Erdos1167.Certificate.Finite.faithful
#check @Erdos1167.Certificate.Finite.models
#print axioms Erdos1167.Certificate.Finite.models
#check @Erdos1167.Certificate.Finite.down
#print axioms Erdos1167.Certificate.Finite.down
#check @Erdos1167.Certificate.Finite.separate_degrees
#print axioms Erdos1167.Certificate.Finite.separate_degrees
#check @Erdos1167.Certificate.Finite.not_higher
#print axioms Erdos1167.Certificate.Finite.not_higher
#check @Erdos1167.Certificate.Finite.separation
#print axioms Erdos1167.Certificate.Finite.separation
#check @Erdos1167.Certificate.Finite.nonimplication
#print axioms Erdos1167.Certificate.Finite.nonimplication
#check @Erdos1167.Certificate.Local.negative
#print axioms Erdos1167.Certificate.Local.negative
#check @Erdos1167.Certificate.Local.joint
#print axioms Erdos1167.Certificate.Local.joint
#check @Erdos1167.Certificate.Local.independence
#print axioms Erdos1167.Certificate.Local.independence
#check @Erdos1167.Certificate.Local.from_supercompact
#print axioms Erdos1167.Certificate.Local.from_supercompact
#check @Erdos1167.Certificate.Local.read
#print axioms Erdos1167.Certificate.Local.read
#check @Erdos1167.Certificate.Local.models
#print axioms Erdos1167.Certificate.Local.models
#check @Erdos1167.Certificate.Local.faithful
#print axioms Erdos1167.Certificate.Local.faithful
#check @Control1167.degreeReading
#print axioms Control1167.degreeReading
#check @Control1167.degreeModel
#print axioms Control1167.degreeModel
#check @Control1167.limitReading
#print axioms Control1167.limitReading
#check @Control1167.finiteNegative
#print axioms Control1167.finiteNegative
#check @Control1167.finiteJoint
#print axioms Control1167.finiteJoint
#check @Control1167.finiteIndependent
#print axioms Control1167.finiteIndependent
#check @Control1167.finiteGap
#print axioms Control1167.finiteGap
#check @Control1167.keepSuper
#print axioms Control1167.keepSuper
#check @Control1167.finiteWeaker
#print axioms Control1167.finiteWeaker
#check @Control1167.noHigher
#print axioms Control1167.noHigher
#check @Puente.Enlace.project_df
#print axioms Puente.Enlace.project_df
#check @Puente.Enlace.translate_iff
#print axioms Puente.Enlace.translate_iff
#check @Puente.Enlace.separation_out
#print axioms Puente.Enlace.separation_out
#check @Puente.Enlace.replacement_out
#print axioms Puente.Enlace.replacement_out
#check @Puente.Enlace.inner_models
#print axioms Puente.Enlace.inner_models
#check @Puente.Enlace.of_vl
#print axioms Puente.Enlace.of_vl
#check @Puente.tr
#print axioms Puente.tr
#check @Puente.models_N
#print axioms Puente.models_N
#check @Puente.Mag.Sequence.chain
#print axioms Puente.Mag.Sequence.chain
#check @Puente.Bounded.toBound
#print axioms Puente.Bounded.toBound
#check @Puente.Bounded.least_iff
#print axioms Puente.Bounded.least_iff
#check @Puente.Bounded.Bound.enclose
#print axioms Puente.Bounded.Bound.enclose
#check @Puente.Bounded.amplify
#print axioms Puente.Bounded.amplify
#check @Puente.Bounded.expandBeth
#print axioms Puente.Bounded.expandBeth
#check @Puente.Bounded.localSch
#print axioms Puente.Bounded.localSch
#check @Puente.Bounded.Reflection.witness
#print axioms Puente.Bounded.Reflection.witness
#check @Puente.Bounded.lowOld
#print axioms Puente.Bounded.lowOld
#check @Puente.Bounded.cohenOld
#print axioms Puente.Bounded.cohenOld
#check @Puente.Bounded.cohen
#print axioms Puente.Bounded.cohen
#check @Puente.Bounded.counter
#print axioms Puente.Bounded.counter
#check @Puente.Bounded.realize_support
#print axioms Puente.Bounded.realize_support
#check @Puente.Bounded.Hereditary.exists_model
#print axioms Puente.Bounded.Hereditary.exists_model
#check @Puente.Bounded.small_preserves
#print axioms Puente.Bounded.small_preserves
#check @Puente.Bounded.small_super
#print axioms Puente.Bounded.small_super
#check @Puente.Bounded.Collapse.closure
#print axioms Puente.Bounded.Collapse.closure
#check @Puente.Bounded.Collapse.enumerate
#print axioms Puente.Bounded.Collapse.enumerate
#check @Puente.Bounded.Collapse.sch
#print axioms Puente.Bounded.Collapse.sch
#check @Puente.Bounded.Collapse.witness
#print axioms Puente.Bounded.Collapse.witness
#check @Puente.Bounded.Chain.cohen
#print axioms Puente.Bounded.Chain.cohen
#check @Puente.Bounded.Chain.preserve
#print axioms Puente.Bounded.Chain.preserve
#check @Puente.Bounded.Chain.power_le
#print axioms Puente.Bounded.Chain.power_le
#check @Puente.Bounded.cohen_power
#print axioms Puente.Bounded.cohen_power
#check @Puente.Bounded.mag_power
#print axioms Puente.Bounded.mag_power
#check @Puente.Bounded.interval
#print axioms Puente.Bounded.interval
#check @Puente.Bounded.large_gap
#print axioms Puente.Bounded.large_gap
#check @Puente.Bounded.Retains.witness
#print axioms Puente.Bounded.Retains.witness
#check @Puente.Bounded.Slice.reflects
#print axioms Puente.Bounded.Slice.reflects
#check @Puente.Bounded.Slice.unbounded
#print axioms Puente.Bounded.Slice.unbounded
#check @Puente.Bounded.Slice.smaller
#print axioms Puente.Bounded.Slice.smaller
#check @Puente.Bounded.Slice.Segment.zfc
#print axioms Puente.Bounded.Slice.Segment.zfc
#check @Puente.Bounded.Slice.truncate
#print axioms Puente.Bounded.Slice.truncate
#check @Puente.Bounded.Slice.cut_degree
#print axioms Puente.Bounded.Slice.cut_degree
#check @Puente.Bounded.Finite.prepare
#print axioms Puente.Bounded.Finite.prepare
#check @Puente.Bounded.Finite.prepared
#print axioms Puente.Bounded.Finite.prepared
#check @Puente.Bounded.Finite.at_power
#print axioms Puente.Bounded.Finite.at_power
#check @Puente.Bounded.Finite.cohen
#print axioms Puente.Bounded.Finite.cohen
#check @Puente.Bounded.Finite.keep
#print axioms Puente.Bounded.Finite.keep
#check @Puente.Bounded.Finite.finish
#print axioms Puente.Bounded.Finite.finish
#check @Puente.Bounded.Finite.counter
#print axioms Puente.Bounded.Finite.counter
#check @Puente.Bounded.Finite.Profile.gap
#print axioms Puente.Bounded.Finite.Profile.gap
#check @Puente.Bounded.Finite.carry
#print axioms Puente.Bounded.Finite.carry
#check @Puente.Sky.Room.make
#print axioms Puente.Sky.Room.make
#check @Puente.Sky.Room.inacc
#print axioms Puente.Sky.Room.inacc
#check @Puente.Sky.Room.segment
#print axioms Puente.Sky.Room.segment
#check @Puente.Prepare.Schedule.Short.projected
#print axioms Puente.Prepare.Schedule.Short.projected
#check @Puente.Prepare.Schedule.Short.master_exists
#print axioms Puente.Prepare.Schedule.Short.master_exists
#check @Puente.Prepare.Schedule.Short.forecastFinite
#print axioms Puente.Prepare.Schedule.Short.forecastFinite
#check @Puente.Prepare.Schedule.Short.finiteAction
#print axioms Puente.Prepare.Schedule.Short.finiteAction
#check @Puente.Cohen.on_checked
#print axioms Puente.Cohen.on_checked
#check @Puente.Cohen.marks_size
#print axioms Puente.Cohen.marks_size
#check @Puente.Cohen.diagram_size
#print axioms Puente.Cohen.diagram_size
#check @Puente.Cohen.profile_size
#print axioms Puente.Cohen.profile_size
#check @Puente.Prepare.Schedule.term_pool
#print axioms Puente.Prepare.Schedule.term_pool
#check @Puente.Prepare.guard_pool
#print axioms Puente.Prepare.guard_pool
#check @Erdos1167.Certificate.Transfer.shared_theory
#print axioms Erdos1167.Certificate.Transfer.shared_theory
#check @Erdos1167.Certificate.Transfer.constructible_interpretation
#print axioms Erdos1167.Certificate.Transfer.constructible_interpretation
#check @Puente.rd_itp_sentence
#print axioms Puente.rd_itp_sentence
#check @Puente.models_L_GCH
#print axioms Puente.models_L_GCH
#check @Puente.consistent_GCH
#print axioms Puente.consistent_GCH
#check @OAI.PartitionConsistency.Completeness.consistent_iff_has_countable_model
#print axioms OAI.PartitionConsistency.Completeness.consistent_iff_has_countable_model
#check @OAI.PartitionConsistency.consistent_of_model
#print axioms OAI.PartitionConsistency.consistent_of_model
#check @OAI.PartitionConsistency.ZFUniverse.exists_countable_transitive_ZFC
#print axioms OAI.PartitionConsistency.ZFUniverse.exists_countable_transitive_ZFC
#check @Puente.Enlace.positive_of_wf
#print axioms Puente.Enlace.positive_of_wf
#check @Erdos1167.Certificate.Squares.from_upper
#print axioms Erdos1167.Certificate.Squares.from_upper
#check @Erdos1167.Certificate.Measure.kappa_iff
#print axioms Erdos1167.Certificate.Measure.kappa_iff
#check @Erdos1167.Certificate.Measure.global_iff
#print axioms Erdos1167.Certificate.Measure.global_iff
#check @Erdos1167.Certificate.Measure.one_support_suffices
#print axioms Erdos1167.Certificate.Measure.one_support_suffices
#check @Puente.Prepare.pool_tight
#print axioms Puente.Prepare.pool_tight
#check @Puente.Bounded.Finite.enlarge
#print axioms Puente.Bounded.Finite.enlarge
#check @Puente.Bounded.Finite.tinySize
#print axioms Puente.Bounded.Finite.tinySize
#check @Puente.Prepare.Schedule.Short.poset_size_tight
#print axioms Puente.Prepare.Schedule.Short.poset_size_tight
