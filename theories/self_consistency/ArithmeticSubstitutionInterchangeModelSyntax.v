(** One bounded package of thirteen auxiliary tables for every original substitution-interchange instance over a fixed source carrier. No term, scope, reduction or substitution witness is part of model existence. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeModelBounds ArithmeticRawStaticModelSyntax ArithmeticRawSubstitutionModelSyntax ArithmeticRawSubstitutionSetup ArithmeticFiniteSetActions ArithmeticWitnessAssignments ArithmeticHornModelSubstitution.
Module ArithmeticSubstitutionInterchangeModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeModelBounds.ArithmeticSubstitutionInterchangeModelBounds ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition storage C:=Add (capacity (Succ (inputs C)))
 (Add (ArithmeticRawStaticModelSyntax.storage (inputs C) (compact C))
 (Add (capacity (Succ (lift_scopes C)))
 (Add (ArithmeticRawStaticModelSyntax.storage (lift_scopes C) (output C)) (capacity (Succ (lifts C)))))).
Lemma storage_rename C f : rename_term f (storage C)=storage (rename_term f C).
Proof. unfold storage,capacity;cbn [rename_term];rewrite !ArithmeticRawStaticModelSyntax.storage_rename,!inputs_rename,!compact_rename,!lift_scopes_rename,!output_rename,!lifts_rename;reflexivity. Qed.
Lemma storage_subst C f : subst_term f (storage C)=storage (subst_term f C).
Proof. unfold storage,capacity;cbn [subst_term];rewrite !ArithmeticRawStaticModelSyntax.storage_subst,!inputs_subst,!compact_subst,!lift_scopes_subst,!output_subst,!lifts_subst;reflexivity. Qed.
Definition instance C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2:=SubstitutionInterchangeParameters C R
 (ArithmeticRawStaticModelSyntax.instance (inputs C) S0 (compact C) R0 T0 U0 Q0 D0)
 (ArithmeticRawStaticModelSyntax.instance (lift_scopes C) S1 (output C) R1 T1 U1 Q1 D1) (lifts C) T2.
Lemma instance_rename C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 f : rename_parameters f (instance C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2)=instance (rename_term f C) (rename_term f R) (rename_term f S0) (rename_term f R0) (rename_term f T0) (rename_term f U0) (rename_term f Q0) (rename_term f D0) (rename_term f S1) (rename_term f R1) (rename_term f T1) (rename_term f U1) (rename_term f Q1) (rename_term f D1) (rename_term f T2).
Proof. unfold instance,rename_parameters,map_parameters,ArithmeticRawStaticModelSyntax.instance,ArithmeticRawSubstitutionSetup.map_parameters;cbn [rename_term subst_term source_bound source_table compact_setup cancellation_setup lift_bound lift_table ArithmeticRawSubstitutionSetup.source_bound ArithmeticRawSubstitutionSetup.source_table ArithmeticRawSubstitutionSetup.offset_bound ArithmeticRawSubstitutionSetup.offset_syntax ArithmeticRawSubstitutionSetup.offset_table ArithmeticRawSubstitutionSetup.shift_bound ArithmeticRawSubstitutionSetup.shift_table ArithmeticRawSubstitutionSetup.scope_bound ArithmeticRawSubstitutionSetup.scope_table ArithmeticRawSubstitutionSetup.target_bound ArithmeticRawSubstitutionSetup.target_table ArithmeticRawSubstitutionSetup.replacement_context ArithmeticRawSubstitutionSetup.replacement];rewrite !ArithmeticRawSubstitutionModelSyntax.offsets_rename,!ArithmeticRawSubstitutionModelSyntax.shifts_rename,!ArithmeticRawSubstitutionModelSyntax.scopes_rename,!inputs_rename,compact_rename,!lift_scopes_rename,output_rename,lifts_rename;reflexivity. Qed.
Lemma instance_subst C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 f : subst_parameters f (instance C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2)=instance (subst_term f C) (subst_term f R) (subst_term f S0) (subst_term f R0) (subst_term f T0) (subst_term f U0) (subst_term f Q0) (subst_term f D0) (subst_term f S1) (subst_term f R1) (subst_term f T1) (subst_term f U1) (subst_term f Q1) (subst_term f D1) (subst_term f T2).
Proof. unfold instance,subst_parameters,map_parameters,ArithmeticRawStaticModelSyntax.instance,ArithmeticRawSubstitutionSetup.map_parameters;cbn [rename_term subst_term source_bound source_table compact_setup cancellation_setup lift_bound lift_table ArithmeticRawSubstitutionSetup.source_bound ArithmeticRawSubstitutionSetup.source_table ArithmeticRawSubstitutionSetup.offset_bound ArithmeticRawSubstitutionSetup.offset_syntax ArithmeticRawSubstitutionSetup.offset_table ArithmeticRawSubstitutionSetup.shift_bound ArithmeticRawSubstitutionSetup.shift_table ArithmeticRawSubstitutionSetup.scope_bound ArithmeticRawSubstitutionSetup.scope_table ArithmeticRawSubstitutionSetup.target_bound ArithmeticRawSubstitutionSetup.target_table ArithmeticRawSubstitutionSetup.replacement_context ArithmeticRawSubstitutionSetup.replacement];rewrite !ArithmeticRawSubstitutionModelSyntax.offsets_subst,!ArithmeticRawSubstitutionModelSyntax.shifts_subst,!ArithmeticRawSubstitutionModelSyntax.scopes_subst,!inputs_subst,compact_subst,!lift_scopes_subst,output_subst,lifts_subst;reflexivity. Qed.
Definition point C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2:=And (model (inputs C) S0 (Succ (inputs C)))
 (And (ArithmeticRawStaticModelSyntax.point (inputs C) (compact C) R0 T0 U0 Q0 D0)
 (And (model (lift_scopes C) S1 (Succ (lift_scopes C)))
 (And (ArithmeticRawStaticModelSyntax.point (lift_scopes C) (output C) R1 T1 U1 Q1 D1)
 (model (lifts C) T2 (Succ (lifts C)))))).
Definition package C:=exists_block 13 (storage C) (point (up 13 C) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_rename C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 f : rename_formula f (point C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2)=point (rename_term f C) (rename_term f S0) (rename_term f R0) (rename_term f T0) (rename_term f U0) (rename_term f Q0) (rename_term f D0) (rename_term f S1) (rename_term f R1) (rename_term f T1) (rename_term f U1) (rename_term f Q1) (rename_term f D1) (rename_term f T2).
Proof.
 lazymatch goal with |- _ = ?rhs => change (And (rename_formula f (model (inputs C) S0 (Succ (inputs C))))
 (And (rename_formula f (ArithmeticRawStaticModelSyntax.point (inputs C) (compact C) R0 T0 U0 Q0 D0))
 (And (rename_formula f (model (lift_scopes C) S1 (Succ (lift_scopes C))))
 (And (rename_formula f (ArithmeticRawStaticModelSyntax.point (lift_scopes C) (output C) R1 T1 U1 Q1 D1))
 (rename_formula f (model (lifts C) T2 (Succ (lifts C))))))) = rhs) end.
 rewrite !model_rename,!ArithmeticRawStaticModelSyntax.point_rename;cbn [rename_term];rewrite !inputs_rename,compact_rename,!lift_scopes_rename,output_rename,!lifts_rename;reflexivity. Qed.
Lemma point_subst C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 f : subst_formula f (point C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2)=point (subst_term f C) (subst_term f S0) (subst_term f R0) (subst_term f T0) (subst_term f U0) (subst_term f Q0) (subst_term f D0) (subst_term f S1) (subst_term f R1) (subst_term f T1) (subst_term f U1) (subst_term f Q1) (subst_term f D1) (subst_term f T2).
Proof.
 lazymatch goal with |- _ = ?rhs => change (And (subst_formula f (model (inputs C) S0 (Succ (inputs C))))
 (And (subst_formula f (ArithmeticRawStaticModelSyntax.point (inputs C) (compact C) R0 T0 U0 Q0 D0))
 (And (subst_formula f (model (lift_scopes C) S1 (Succ (lift_scopes C))))
 (And (subst_formula f (ArithmeticRawStaticModelSyntax.point (lift_scopes C) (output C) R1 T1 U1 Q1 D1))
 (subst_formula f (model (lifts C) T2 (Succ (lifts C))))))) = rhs) end.
 rewrite !ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticRawStaticModelSyntax.point_subst;cbn [subst_term];rewrite !inputs_subst,compact_subst,!lift_scopes_subst,output_subst,!lifts_subst;reflexivity. Qed.
Lemma package_rename C f : rename_formula f (package C)=package (rename_term f C).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma package_subst C f : subst_formula f (package C)=package (subst_term f C).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma point_bounded C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 : bounded (point C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2).
Proof. unfold point;apply bounded_and;[apply ArithmeticRawSubstitutionModelSyntax.original_bounded|apply bounded_and;[apply ArithmeticRawStaticModelSyntax.point_bounded|]].
 apply bounded_and;[apply ArithmeticRawSubstitutionModelSyntax.original_bounded|apply bounded_and;[apply ArithmeticRawStaticModelSyntax.point_bounded|apply ArithmeticRawSubstitutionModelSyntax.original_bounded]]. Qed.
Lemma package_bounded C : bounded (package C).
Proof. apply exists_bounded,point_bounded. Qed.
Definition introduce G C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2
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
 (BT2:derives G (Le T2 (capacity (Succ (lifts C)))))
 (HP:derives G (point C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2)) : derives G (package C).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 13 _ _ (fun z=>match z with 1=>D1|2=>Q1|3=>U1|4=>T1|5=>R1|6=>S1|7=>D0|8=>Q0|9=>U0|10=>T0|11=>R0|12=>S0|0=>T2|_=>S0 end)).
 - intros [|[|[|[|[|[|[|[|[|[|[|[|[|z]]]]]]]]]]]]] Hz;try lia;unfold storage.
   + eapply transitive;[exact BT2|]. do 4 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BD1|]. eapply transitive;[apply extend_right|]. do 3 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BQ1|]. eapply transitive;[apply extend_right|]. do 3 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BU1|]. eapply transitive;[apply extend_right|]. do 3 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BT1|]. eapply transitive;[apply extend_right|]. do 3 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BR1|]. eapply transitive;[apply extend_right|]. do 3 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BS1|]. eapply transitive;[apply extend_right|]. do 2 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BD0|]. eapply transitive;[apply extend_right|]. do 1 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BQ0|]. eapply transitive;[apply extend_right|]. do 1 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BU0|]. eapply transitive;[apply extend_right|]. do 1 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BT0|]. eapply transitive;[apply extend_right|]. do 1 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BR0|]. eapply transitive;[apply extend_right|]. do 1 (eapply transitive;[|apply extend_left]);apply reflexive.
   + eapply transitive;[exact BS0|]. apply extend_right.
 - rewrite point_subst,assign_up;cbn [subst_term];exact HP. Defined.

End ArithmeticSubstitutionInterchangeModelSyntax.
