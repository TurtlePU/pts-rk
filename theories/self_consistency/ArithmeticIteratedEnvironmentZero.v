(** Bounded append output with its source-dependent envelope and original scope of the summed length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticIteratedEnvironmentSetup ArithmeticWitnessAssignments ArithmeticEnvironmentAppendShiftSyntax ArithmeticOffsetEnvironmentSyntax ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentIdentity ArithmeticOffsetEnvironmentTotality ArithmeticEnvironmentAppendTotality ArithmeticElementaryIdentitySyntax ArithmeticVariableListSyntax ArithmeticDomainDeductions ArithmeticLiftedEnvironmentSyntax ArithmeticHereditaryCarrier ArithmeticOffsetEnvironmentCoherence ArithmeticEnvironmentAppendShift ArithmeticCallBounds ArithmeticIteratedEnvironmentSuccessorSyntax ArithmeticEnvironmentAppendView ArithmeticIdentityEnvironmentViews ArithmeticIdentityEnvironmentFunctionality ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticIteratedEnvironmentSuccessorNodes ArithmeticOffsetEnvironmentZero ArithmeticIteratedEnvironmentConstruction.
Module ArithmeticIteratedEnvironmentZero.
Import ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds.
Import ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Import ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Import ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.
Import ArithmeticIteratedEnvironmentSuccessorSyntax.ArithmeticIteratedEnvironmentSuccessorSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning.
Definition from_parts G P E L M I (HM:derives G (conditions P)) (HF:derives G (mapped P Zero E M))
 (HI:derives G (identity P Zero I)) (HA:derives G (appended P M I L)) : derives G (Eq L E).
Proof.
 pose proof (ArithmeticOffsetEnvironmentZero.zero_identity G (offset_parameters P) E M (offset_conditions G P HM) HF) as EM.
 pose proof (ArithmeticIdentityEnvironmentViews.empty_value G (completion_bound P) (completion_table P) (Succ (completion_bound P)) (completion_worker P) I (worker_model G P HM) HI) as EI.
 eapply ArithmeticEquality.transitivity;[|exact EM].
 eapply ArithmeticEnvironmentAppendView.empty_value;[exact (append_model G P HM)|].
 eapply transport;[|exact HA];split;[apply eq_reflexivity|split;[exact EI|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition zero_identity G P E L (HM:derives G (conditions P)) (HF:derives G (represented P Zero E L)) : derives G (Eq L E).
Proof.
 pose proof (push 2 (completion_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 unfold represented in HF;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HF].
 unfold raise;cbn [rename_formula].
 eapply from_parts;[relax PM|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition output_equal G P d E L H (HE:derives G (Eq L H)) (HF:derives G (represented P d E L)) : derives G (represented P d E H).
Proof.
 pose proof (eq_subst G L H (represented (rename_parameters Datatypes.S P) (shift_term d) (shift_term E) (Var 0))) as D.
 unfold inst in D;rewrite !represented_subst in D;cbn [subst_term replace_zero] in D;rewrite !parameters_inst,!instantiate_shift_term in D.
 exact (D HE HF).
Defined.
Definition zero_fact G P n k E (HM:derives G (conditions P)) (HE:derives G (source_scoped P n k E)) : derives G (represented P Zero E E).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentConstruction.construct G P Zero n k E HM (ArithmeticOrderDeductions.zero _ _) HE)|].
 unfold shift_formula;rewrite represented_rename.
 match goal with |-derives ?C _=>assert (HR:derives C (represented (rename_parameters Datatypes.S P) Zero (shift_term E) (Var 0))) end.
 - eapply and_left;eapply and_right;apply here.
 - eapply output_equal;[eapply zero_identity;[relax PM|exact HR]|exact HR].
Defined.
End ArithmeticIteratedEnvironmentZero.
Print Assumptions ArithmeticIteratedEnvironmentZero.zero_identity.
Print Assumptions ArithmeticIteratedEnvironmentZero.zero_fact.
