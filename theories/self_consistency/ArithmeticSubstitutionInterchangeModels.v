(** Construct all thirteen original and offset tables once per source carrier. The ready lemma derives the literal interchange setup and every numeric capacity. Model existence is independent of term or reduction witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeModelBounds ArithmeticSubstitutionInterchangeModelSyntax ArithmeticRawStaticModelSyntax ArithmeticRawStaticModels ArithmeticOriginalModelExistence ArithmeticFiniteSetActions.
Module ArithmeticSubstitutionInterchangeModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeModelBounds.ArithmeticSubstitutionInterchangeModelBounds ArithmeticSubstitutionInterchangeModelSyntax.ArithmeticSubstitutionInterchangeModelSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition ready G C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 (MR:derives G (model C R (Succ C))) (HP:derives G (point C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2)) : derives G (conditions (instance C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2)).
Proof.
 pose proof (and_left _ _ _ HP) as M0.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as Mraw0.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as M1.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP)))) as Mraw1.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP)))) as MT.
 unfold conditions;apply and_intro;[exact (ArithmeticRawStaticModels.ready G (inputs C) S0 (compact C) R0 T0 U0 Q0 D0 M0 (reflexive _ _) Mraw0)|].
 apply and_intro;[exact (ArithmeticRawStaticModels.ready G (lift_scopes C) S1 (output C) R1 T1 U1 Q1 D1 M1 (raw_output G C) Mraw1)|].
 apply and_intro;[exact MR|apply and_intro;[exact MT|]].
 do 3 (apply and_intro;[apply reflexive|]). apply and_intro;[apply transport_output|apply eq_reflexivity]. Defined.
Definition from_tables G C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 (M0:derives G (model (inputs C) S0 (Succ (inputs C))))
 (Mraw0:derives G (ArithmeticRawStaticModelSyntax.point (inputs C) (compact C) R0 T0 U0 Q0 D0))
 (M1:derives G (model (lift_scopes C) S1 (Succ (lift_scopes C))))
 (Mraw1:derives G (ArithmeticRawStaticModelSyntax.point (lift_scopes C) (output C) R1 T1 U1 Q1 D1))
 (MT:derives G (model (lifts C) T2 (Succ (lifts C))))
 (BS0:derives G (Le S0 (capacity (Succ (inputs C)))))
 (BR0:derives G (Le R0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BT0:derives G (Le T0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BU0:derives G (Le U0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BQ0:derives G (Le Q0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BD0:derives G (Le D0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BS1:derives G (Le S1 (capacity (Succ (lift_scopes C)))))
 (BR1:derives G (Le R1 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C))))
 (BT1:derives G (Le T1 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C))))
 (BU1:derives G (Le U1 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C))))
 (BQ1:derives G (Le Q1 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C))))
 (BD1:derives G (Le D1 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C))))
 (BT2:derives G (Le T2 (capacity (Succ (lifts C))))) : derives G (package C).
Proof.
 eapply introduce;[exact BS0|exact BR0|exact BT0|exact BU0|exact BQ0|exact BD0|exact BS1|exact BR1|exact BT1|exact BU1|exact BQ1|exact BD1|exact BT2|].
 unfold point;apply and_intro;[exact M0|apply and_intro;[exact Mraw0|apply and_intro;[exact M1|apply and_intro;assumption]]]. Defined.
Definition after_cancel G C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 (M0:derives G (model (inputs C) S0 (Succ (inputs C))))
 (Mraw0:derives G (ArithmeticRawStaticModelSyntax.point (inputs C) (compact C) R0 T0 U0 Q0 D0))
 (M1:derives G (model (lift_scopes C) S1 (Succ (lift_scopes C))))
 (Mraw1:derives G (ArithmeticRawStaticModelSyntax.point (lift_scopes C) (output C) R1 T1 U1 Q1 D1))
 (BS0:derives G (Le S0 (capacity (Succ (inputs C)))))
 (BR0:derives G (Le R0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BT0:derives G (Le T0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BU0:derives G (Le U0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BQ0:derives G (Le Q0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BD0:derives G (Le D0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BS1:derives G (Le S1 (capacity (Succ (lift_scopes C)))))
 (BR1:derives G (Le R1 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C))))
 (BT1:derives G (Le T1 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C))))
 (BU1:derives G (Le U1 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C))))
 (BQ1:derives G (Le Q1 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C))))
 (BD1:derives G (Le D1 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)))) : derives G (package C).
Proof.
 pose proof (renaming _ _ Datatypes.S M0) as PM0;rewrite model_rename in PM0;cbn [rename_term] in PM0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PM0.
 pose proof (renaming _ _ Datatypes.S Mraw0) as PMraw0;rewrite ArithmeticRawStaticModelSyntax.point_rename in PMraw0;cbn [rename_term] in PMraw0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PMraw0.
 pose proof (renaming _ _ Datatypes.S M1) as PM1;rewrite model_rename in PM1;cbn [rename_term] in PM1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PM1.
 pose proof (renaming _ _ Datatypes.S Mraw1) as PMraw1;rewrite ArithmeticRawStaticModelSyntax.point_rename in PMraw1;cbn [rename_term] in PMraw1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PMraw1.
 pose proof (renaming _ _ Datatypes.S BS0) as PBS0;unfold capacity in PBS0;cbn [rename_formula rename_term] in PBS0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBS0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;unfold capacity in PBR0;cbn [rename_formula rename_term] in PBR0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S BT0) as PBT0;unfold capacity in PBT0;cbn [rename_formula rename_term] in PBT0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBT0.
 pose proof (renaming _ _ Datatypes.S BU0) as PBU0;unfold capacity in PBU0;cbn [rename_formula rename_term] in PBU0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBU0.
 pose proof (renaming _ _ Datatypes.S BQ0) as PBQ0;unfold capacity in PBQ0;cbn [rename_formula rename_term] in PBQ0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBQ0.
 pose proof (renaming _ _ Datatypes.S BD0) as PBD0;unfold capacity in PBD0;cbn [rename_formula rename_term] in PBD0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBD0.
 pose proof (renaming _ _ Datatypes.S BS1) as PBS1;unfold capacity in PBS1;cbn [rename_formula rename_term] in PBS1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBS1.
 pose proof (renaming _ _ Datatypes.S BR1) as PBR1;unfold capacity in PBR1;cbn [rename_formula rename_term] in PBR1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBR1.
 pose proof (renaming _ _ Datatypes.S BT1) as PBT1;unfold capacity in PBT1;cbn [rename_formula rename_term] in PBT1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBT1.
 pose proof (renaming _ _ Datatypes.S BU1) as PBU1;unfold capacity in PBU1;cbn [rename_formula rename_term] in PBU1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBU1.
 pose proof (renaming _ _ Datatypes.S BQ1) as PBQ1;unfold capacity in PBQ1;cbn [rename_formula rename_term] in PBQ1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBQ1.
 pose proof (renaming _ _ Datatypes.S BD1) as PBD1;unfold capacity in PBD1;cbn [rename_formula rename_term] in PBD1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBD1.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (lifts C) (Succ (lifts C))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V.
 eapply ex_elim;[exact V|]. unfold shift_formula;rewrite package_rename.
 eapply (from_tables _ (shift_term C) (shift_term S0) (shift_term R0) (shift_term T0) (shift_term U0) (shift_term Q0) (shift_term D0) (shift_term S1) (shift_term R1) (shift_term T1) (shift_term U1) (shift_term Q1) (shift_term D1) (Var 0)).
 - apply under;exact PM0.
 - apply under;exact PMraw0.
 - apply under;exact PM1.
 - apply under;exact PMraw1.
 - eapply and_right;apply here.
 - apply under;exact PBS0.
 - apply under;exact PBR0.
 - apply under;exact PBT0.
 - apply under;exact PBU0.
 - apply under;exact PBQ0.
 - apply under;exact PBD0.
 - apply under;exact PBS1.
 - apply under;exact PBR1.
 - apply under;exact PBT1.
 - apply under;exact PBU1.
 - apply under;exact PBQ1.
 - apply under;exact PBD1.
 - eapply and_left;apply here.
 Defined.
Definition after_scope G C S0 R0 T0 U0 Q0 D0 S1 (M0:derives G (model (inputs C) S0 (Succ (inputs C))))
 (Mraw0:derives G (ArithmeticRawStaticModelSyntax.point (inputs C) (compact C) R0 T0 U0 Q0 D0))
 (M1:derives G (model (lift_scopes C) S1 (Succ (lift_scopes C))))
 (BS0:derives G (Le S0 (capacity (Succ (inputs C)))))
 (BR0:derives G (Le R0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BT0:derives G (Le T0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BU0:derives G (Le U0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BQ0:derives G (Le Q0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BD0:derives G (Le D0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BS1:derives G (Le S1 (capacity (Succ (lift_scopes C))))) : derives G (package C).
Proof.
 pose proof (ArithmeticRawStaticModels.construct G (lift_scopes C) (output C)) as Hmodels.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G _ M0) as PM0;unfold raise in PM0;rewrite model_rename in PM0;cbn [rename_term] in PM0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PM0.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G _ Mraw0) as PMraw0;unfold raise in PMraw0;rewrite ArithmeticRawStaticModelSyntax.point_rename in PMraw0;cbn [rename_term] in PMraw0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PMraw0.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G _ M1) as PM1;unfold raise in PM1;rewrite model_rename in PM1;cbn [rename_term] in PM1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PM1.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G _ BS0) as PBS0;unfold raise in PBS0;unfold capacity in PBS0;cbn [rename_formula rename_term] in PBS0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBS0.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G _ BR0) as PBR0;unfold raise in PBR0;unfold capacity in PBR0;cbn [rename_formula rename_term] in PBR0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBR0.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G _ BT0) as PBT0;unfold raise in PBT0;unfold capacity in PBT0;cbn [rename_formula rename_term] in PBT0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBT0.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G _ BU0) as PBU0;unfold raise in PBU0;unfold capacity in PBU0;cbn [rename_formula rename_term] in PBU0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBU0.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G _ BQ0) as PBQ0;unfold raise in PBQ0;unfold capacity in PBQ0;cbn [rename_formula rename_term] in PBQ0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBQ0.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G _ BD0) as PBD0;unfold raise in PBD0;unfold capacity in PBD0;cbn [rename_formula rename_term] in PBD0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBD0.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G _ BS1) as PBS1;unfold raise in PBS1;unfold capacity in PBS1;cbn [rename_formula rename_term] in PBS1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBS1.
 pose proof (ArithmeticClauseAssignments.variable_bound 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G 0 ltac:(lia)) as V0;unfold up in V0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V0.
 pose proof (ArithmeticClauseAssignments.variable_bound 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G 1 ltac:(lia)) as V1;unfold up in V1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V1.
 pose proof (ArithmeticClauseAssignments.variable_bound 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G 2 ltac:(lia)) as V2;unfold up in V2;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V2.
 pose proof (ArithmeticClauseAssignments.variable_bound 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G 3 ltac:(lia)) as V3;unfold up in V3;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V3.
 pose proof (ArithmeticClauseAssignments.variable_bound 5 (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) G 4 ltac:(lia)) as V4;unfold up in V4;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V4.
 unfold ArithmeticRawStaticModelSyntax.package,up in Hmodels;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in Hmodels;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hmodels].
 unfold raise;rewrite package_rename.
 eapply (after_cancel _ (up 5 C) (up 5 S0) (up 5 R0) (up 5 T0) (up 5 U0) (up 5 Q0) (up 5 D0) (up 5 S1) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply under;exact PM0.
 - apply under;exact PMraw0.
 - apply under;exact PM1.
 - apply here.
 - apply under;exact PBS0.
 - apply under;exact PBR0.
 - apply under;exact PBT0.
 - apply under;exact PBU0.
 - apply under;exact PBQ0.
 - apply under;exact PBD0.
 - apply under;exact PBS1.
 - apply under;exact V4.
 - apply under;exact V3.
 - apply under;exact V2.
 - apply under;exact V1.
 - apply under;exact V0.
 Defined.
Definition after_compact G C S0 R0 T0 U0 Q0 D0 (M0:derives G (model (inputs C) S0 (Succ (inputs C))))
 (Mraw0:derives G (ArithmeticRawStaticModelSyntax.point (inputs C) (compact C) R0 T0 U0 Q0 D0))
 (BS0:derives G (Le S0 (capacity (Succ (inputs C)))))
 (BR0:derives G (Le R0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BT0:derives G (Le T0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BU0:derives G (Le U0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BQ0:derives G (Le Q0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))))
 (BD0:derives G (Le D0 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C)))) : derives G (package C).
Proof.
 pose proof (renaming _ _ Datatypes.S M0) as PM0;rewrite model_rename in PM0;cbn [rename_term] in PM0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PM0.
 pose proof (renaming _ _ Datatypes.S Mraw0) as PMraw0;rewrite ArithmeticRawStaticModelSyntax.point_rename in PMraw0;cbn [rename_term] in PMraw0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PMraw0.
 pose proof (renaming _ _ Datatypes.S BS0) as PBS0;unfold capacity in PBS0;cbn [rename_formula rename_term] in PBS0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBS0.
 pose proof (renaming _ _ Datatypes.S BR0) as PBR0;unfold capacity in PBR0;cbn [rename_formula rename_term] in PBR0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBR0.
 pose proof (renaming _ _ Datatypes.S BT0) as PBT0;unfold capacity in PBT0;cbn [rename_formula rename_term] in PBT0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBT0.
 pose proof (renaming _ _ Datatypes.S BU0) as PBU0;unfold capacity in PBU0;cbn [rename_formula rename_term] in PBU0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBU0.
 pose proof (renaming _ _ Datatypes.S BQ0) as PBQ0;unfold capacity in PBQ0;cbn [rename_formula rename_term] in PBQ0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBQ0.
 pose proof (renaming _ _ Datatypes.S BD0) as PBD0;unfold capacity in PBD0;cbn [rename_formula rename_term] in PBD0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBD0.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (lift_scopes C) (Succ (lift_scopes C))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V.
 eapply ex_elim;[exact V|]. unfold shift_formula;rewrite package_rename.
 eapply (after_scope _ (shift_term C) (shift_term S0) (shift_term R0) (shift_term T0) (shift_term U0) (shift_term Q0) (shift_term D0) (Var 0)).
 - apply under;exact PM0.
 - apply under;exact PMraw0.
 - eapply and_right;apply here.
 - apply under;exact PBS0.
 - apply under;exact PBR0.
 - apply under;exact PBT0.
 - apply under;exact PBU0.
 - apply under;exact PBQ0.
 - apply under;exact PBD0.
 - eapply and_left;apply here.
 Defined.
Definition after_input G C S0 (M0:derives G (model (inputs C) S0 (Succ (inputs C))))
 (BS0:derives G (Le S0 (capacity (Succ (inputs C))))) : derives G (package C).
Proof.
 pose proof (ArithmeticRawStaticModels.construct G (inputs C) (compact C)) as Hmodels.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C)) G _ M0) as PM0;unfold raise in PM0;rewrite model_rename in PM0;cbn [rename_term] in PM0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PM0.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C)) G _ BS0) as PBS0;unfold raise in PBS0;unfold capacity in PBS0;cbn [rename_formula rename_term] in PBS0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in PBS0.
 pose proof (ArithmeticClauseAssignments.variable_bound 5 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C)) G 0 ltac:(lia)) as V0;unfold up in V0;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V0.
 pose proof (ArithmeticClauseAssignments.variable_bound 5 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C)) G 1 ltac:(lia)) as V1;unfold up in V1;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V1.
 pose proof (ArithmeticClauseAssignments.variable_bound 5 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C)) G 2 ltac:(lia)) as V2;unfold up in V2;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V2.
 pose proof (ArithmeticClauseAssignments.variable_bound 5 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C)) G 3 ltac:(lia)) as V3;unfold up in V3;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V3.
 pose proof (ArithmeticClauseAssignments.variable_bound 5 (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C)) G 4 ltac:(lia)) as V4;unfold up in V4;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V4.
 unfold ArithmeticRawStaticModelSyntax.package,up in Hmodels;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in Hmodels;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hmodels].
 unfold raise;rewrite package_rename.
 eapply (after_compact _ (up 5 C) (up 5 S0) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply under;exact PM0.
 - apply here.
 - apply under;exact PBS0.
 - apply under;exact V4.
 - apply under;exact V3.
 - apply under;exact V2.
 - apply under;exact V1.
 - apply under;exact V0.
 Defined.
Definition construct G C   : derives G (package C).
Proof.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (inputs C) (Succ (inputs C))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite ?ArithmeticRawStaticModelSyntax.storage_rename,?inputs_rename,?compact_rename,?lift_scopes_rename,?output_rename,?lifts_rename in V.
 eapply ex_elim;[exact V|]. unfold shift_formula;rewrite package_rename.
 eapply (after_input _ (shift_term C)  (Var 0)).
 - eapply and_right;apply here.
 - eapply and_left;apply here.
 Defined.
Definition sentence:=All (package (Var 0)).
Definition universal : derives [] sentence.
Proof. unfold sentence;apply all_intro,construct. Defined.

End ArithmeticSubstitutionInterchangeModels.
