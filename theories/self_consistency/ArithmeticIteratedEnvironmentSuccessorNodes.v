(** Bounded append output with its source-dependent envelope and original scope of the summed length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticIteratedEnvironmentSetup ArithmeticWitnessAssignments ArithmeticEnvironmentAppendShiftSyntax ArithmeticOffsetEnvironmentSyntax ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentIdentity ArithmeticOffsetEnvironmentTotality ArithmeticEnvironmentAppendTotality ArithmeticElementaryIdentitySyntax ArithmeticVariableListSyntax ArithmeticDomainDeductions ArithmeticLiftedEnvironmentSyntax ArithmeticHereditaryCarrier ArithmeticOffsetEnvironmentCoherence ArithmeticEnvironmentAppendShift ArithmeticCallBounds ArithmeticIteratedEnvironmentSuccessorSyntax ArithmeticEnvironmentAppendView ArithmeticIdentityEnvironmentViews ArithmeticIdentityEnvironmentFunctionality ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Module ArithmeticIteratedEnvironmentSuccessorNodes.
Import ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds.
Import ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Import ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Import ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.
Import ArithmeticIteratedEnvironmentSuccessorSyntax.ArithmeticIteratedEnvironmentSuccessorSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning.
Definition from_tail G P d E L H M I N J (HM:derives G (conditions P))
 (HF:derives G (mapped P d E M)) (HA:derives G (appended P M I L)) (HN:derives G (mapped P (Succ d) E N))
 (HS:derives G (fact (completion_worker P) (Succ (completion_bound P)) (slot EnvShift) [I;J]))
 (HH:derives G (appended P N (lifted J) H)) : derives G (step P L H).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite mapped_rename in PF.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite appended_rename in PA.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite mapped_rename in PN;cbn [rename_term] in PN.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 eapply ex_elim;[exact (ArithmeticEnvironmentAppendView.node_view G (append_bound P) Zero Zero (append_table P) N J (unary TVar (nc 0)) H (append_model G P HM) HH)|].
 unfold shift_formula;rewrite step_rename.
 eapply ArithmeticIteratedEnvironmentSuccessorSyntax.introduce;[eapply and_left;eapply and_right;apply here|].
 eapply (ArithmeticEnvironmentAppendShift.through_shifts _ (append_parameters (rename_parameters Datatypes.S P)));
 [apply append_conditions;relax PM|apply append_shift_cover;relax PM|relax PA| | |eapply and_right;eapply and_right;apply here].
 - eapply mapped_shift;[relax PM|relax PF|relax PN].
 - eapply export_shift;[relax PM|relax PS].
Defined.
Definition from_parts G P d E L H M I N J (HM:derives G (conditions P))
 (HF:derives G (mapped P d E M)) (HI:derives G (identity P d I)) (HA:derives G (appended P M I L))
 (HN:derives G (mapped P (Succ d) E N)) (HJ:derives G (identity P (Succ d) J)) (HH:derives G (appended P N J H)) : derives G (step P L H).
Proof.
 pose proof (push 2 (completion_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (completion_bound P) G _ HF) as PF;unfold raise in PF;rewrite mapped_rename in PF.
 pose proof (push 2 (completion_bound P) G _ HI) as PI;unfold raise in PI;rewrite identity_rename in PI.
 pose proof (push 2 (completion_bound P) G _ HA) as PA;unfold raise in PA;rewrite appended_rename in PA.
 pose proof (push 2 (completion_bound P) G _ HN) as PN;unfold raise in PN;rewrite mapped_rename in PN;cbn [rename_term] in PN.
 pose proof (push 2 (completion_bound P) G _ HH) as PH;unfold raise in PH;rewrite appended_rename in PH.
 pose proof (ArithmeticIdentityEnvironmentViews.successor_view G (completion_bound P) (completion_table P) (Succ (completion_bound P)) (completion_worker P) d J (worker_model G P HM) HJ) as HV.
 unfold ArithmeticIdentityEnvironmentViews.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite step_rename.
 match goal with |-derives ?C _=>assert (EI:derives C (Eq (Var 1) (up 2 I))) end.
 - eapply (ArithmeticIdentityEnvironmentFunctionality.identity_unique _ (completion_bound (up_parameters 2 P)) (completion_bound (up_parameters 2 P)));
   [apply original_model;relax PM|apply worker_model;relax PM|eapply and_left;eapply and_right;apply here|relax PI].
 - eapply (from_tail _ (up_parameters 2 P));[relax PM|relax PF|relax PA|relax PN| |].
   + eapply transport;[|eapply and_right;eapply and_right;apply here];split;[exact EI|split;[apply eq_reflexivity|exact tt]].
   + eapply transport;[|relax PH];split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticIteratedEnvironmentSuccessorNodes.
Print Assumptions ArithmeticIteratedEnvironmentSuccessorNodes.from_parts.
