(** One constructed original completion model and one normalized model, with a universal raw weak-step transport law. Auxiliary beta models remain hidden. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawWeakSetup ArithmeticRawWeakSyntax ArithmeticRawWeakTransport ArithmeticRawReplacementTotalSetup ArithmeticRawInterchangeModelSyntax ArithmeticRawInterchangePublicSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticWitnessAssignments.
Module ArithmeticRawWeakModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition instance Q A R N U M:=ArithmeticRawWeakSetup.RawWeakParameters Q A R N U M.
Definition size Q:=ArithmeticRawWeakSetup.output_bound (instance Q Zero Zero Zero Zero Zero).
Definition cap Q:=Add (ArithmeticRawInterchangeModelSyntax.cap Q) (ArithmeticFiniteSetActions.capacity (Succ (size Q))).
Lemma instance_rename Q A R N U M f : ArithmeticRawWeakSetup.rename_parameters f (instance Q A R N U M)=instance (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f A) (rename_term f R) (rename_term f N) (rename_term f U) (rename_term f M).
Proof. reflexivity. Qed.
Lemma size_rename Q f : rename_term f (size Q)=size (ArithmeticRawReplacementTotalSetup.rename_parameters f Q).
Proof. unfold size;rewrite ArithmeticRawWeakSetup.output_bound_rename,instance_rename;reflexivity. Qed.
Lemma cap_rename Q f : rename_term f (cap Q)=cap (ArithmeticRawReplacementTotalSetup.rename_parameters f Q).
Proof. unfold cap,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ArithmeticRawInterchangeModelSyntax.cap_rename,size_rename;reflexivity. Qed.
Lemma instance_subst Q A R N U M f : ArithmeticRawWeakSetup.subst_parameters f (instance Q A R N U M)=instance (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f A) (subst_term f R) (subst_term f N) (subst_term f U) (subst_term f M).
Proof. reflexivity. Qed.
Lemma size_subst Q f : subst_term f (size Q)=size (ArithmeticRawReplacementTotalSetup.subst_parameters f Q).
Proof. unfold size;rewrite ArithmeticRawWeakSetup.output_bound_subst,instance_subst;reflexivity. Qed.
Lemma cap_subst Q f : subst_term f (cap Q)=cap (ArithmeticRawReplacementTotalSetup.subst_parameters f Q).
Proof. unfold cap,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite ArithmeticRawInterchangeModelSyntax.cap_subst,size_subst;reflexivity. Qed.
Definition normalized Q U M:=ArithmeticNormalizedFacts.model (size Q) U (Succ (ArithmeticRawInterchangeModelSyntax.completion_size Q)) M (Succ (size Q)).
Definition law Q A R N U M:=All (ArithmeticRawWeakSyntax.property (instance Q A R N U M)).
Definition point Q A R N U M:=And (ArithmeticRawInterchangeModelSyntax.completion Q U) (And (normalized Q U M) (law Q A R N U M)).
Lemma normalized_rename Q U M f : rename_formula f (normalized Q U M)=normalized (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f U) (rename_term f M).
Proof. unfold normalized;rewrite ArithmeticNormalizedFacts.model_rename;cbn [rename_term];rewrite !size_rename,ArithmeticRawInterchangeModelSyntax.completion_size_rename;reflexivity. Qed.
Lemma law_rename Q A R N U M f : rename_formula f (law Q A R N U M)=law (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f A) (rename_term f R) (rename_term f N) (rename_term f U) (rename_term f M).
Proof. unfold law;cbn [rename_formula];rewrite ArithmeticRawWeakSyntax.property_rename,instance_rename;reflexivity. Qed.
Lemma point_rename Q A R N U M f : rename_formula f (point Q A R N U M)=point (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f A) (rename_term f R) (rename_term f N) (rename_term f U) (rename_term f M).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticRawInterchangeModelSyntax.completion_rename,normalized_rename,law_rename;reflexivity. Qed.
Lemma normalized_subst Q U M f : subst_formula f (normalized Q U M)=normalized (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f U) (subst_term f M).
Proof. unfold normalized;rewrite ArithmeticNeutralTraceSetup.normalized_subst;cbn [subst_term];rewrite !size_subst,ArithmeticRawInterchangeModelSyntax.completion_size_subst;reflexivity. Qed.
Lemma law_subst Q A R N U M f : subst_formula f (law Q A R N U M)=law (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f A) (subst_term f R) (subst_term f N) (subst_term f U) (subst_term f M).
Proof. unfold law;cbn [subst_formula];rewrite ArithmeticRawWeakSyntax.property_subst,instance_subst;reflexivity. Qed.
Lemma point_subst Q A R N U M f : subst_formula f (point Q A R N U M)=point (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f A) (subst_term f R) (subst_term f N) (subst_term f U) (subst_term f M).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticRawInterchangeModelSyntax.completion_subst,normalized_subst,law_subst;reflexivity. Qed.
Definition package Q A R N:=exists_block 2 (cap Q)
 (point (ArithmeticRawReplacementTotalSetup.up_parameters 2 Q) (up 2 A) (up 2 R) (up 2 N) (Var 1) (Var 0)).
Lemma package_rename Q A R N f : rename_formula f (package Q A R N)=package (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f A) (rename_term f R) (rename_term f N).
Proof. unfold package;rewrite block_rename,cap_rename,point_rename,ArithmeticRawReplacementTotalSetup.up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition introduce G Q A R N U M
 (BU:derives G (Le U (ArithmeticRawInterchangeModelSyntax.cap Q)))
 (BM:derives G (Le M (ArithmeticFiniteSetActions.capacity (Succ (size Q)))))
 (HP:derives G (point Q A R N U M)) : derives G (package Q A R N).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>M|_=>U end)).
 - intros [|[|z]] Hz;try lia;eapply transitive;[exact BM|apply extend_left|exact BU|apply extend_right].
 - rewrite point_subst,ArithmeticRawReplacementTotalSetup.parameters_assign;cbn [subst_term];rewrite !assign_up;exact HP.
Defined.

End ArithmeticRawWeakModelSyntax.
