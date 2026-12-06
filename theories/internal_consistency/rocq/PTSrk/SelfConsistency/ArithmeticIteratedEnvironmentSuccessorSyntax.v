(** Bounded append output with its source-dependent envelope and original scope of the summed length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticIteratedEnvironmentSetup ArithmeticWitnessAssignments ArithmeticEnvironmentAppendShiftSyntax ArithmeticOffsetEnvironmentSyntax ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentIdentity ArithmeticOffsetEnvironmentTotality ArithmeticEnvironmentAppendTotality ArithmeticElementaryIdentitySyntax ArithmeticVariableListSyntax ArithmeticDomainDeductions ArithmeticLiftedEnvironmentSyntax ArithmeticHereditaryCarrier ArithmeticOffsetEnvironmentCoherence ArithmeticEnvironmentAppendShift ArithmeticCallBounds.
Module ArithmeticIteratedEnvironmentSuccessorSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds.
Import ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Import ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Import ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.
Definition step P L H:=BEx (target_bound P) (And (Eq (shift_term H) (lifted (Var 0))) (envshift (rename_parameters Datatypes.S P) (shift_term L) (Var 0))).
Lemma step_bounded P L H : bounded (step P L H).
Proof. apply bounded_ex,bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma step_rename P L H f : rename_formula f (step P L H)=step (rename_parameters f P) (rename_term f L) (rename_term f H).
Proof. unfold step,BEx;cbn [rename_formula rename_term];rewrite envshift_rename,lifted_rename,!rename_shift,parameters_shift;reflexivity. Qed.
Definition introduce G P L H D (HE:derives G (Eq H (lifted D))) (HS:derives G (envshift P L D)) : derives G (step P L H).
Proof.
 apply (ex_intro _ _ D);cbn [inst subst_formula subst_term replace_zero];rewrite envshift_subst,lifted_subst,parameters_inst,!instantiate_shift_term.
 apply and_intro;[apply reflects;exact (field_bound G (target_table P) (Succ (target_bound P)) (slot EnvShift) [L;D] 1 HS)|apply and_intro;assumption].
Defined.
Definition export_shift G P E F (HM:derives G (conditions P))
 (HF:derives G (fact (completion_worker P) (Succ (completion_bound P)) (slot EnvShift) [E;F])) : derives G (envshift P E F).
Proof.
 exact (ArithmeticHereditaryCarrier.two_model_fact G (completion_bound P) (target_bound P) (completion_bound P) (completion_bound P)
 (completion_table P) (completion_table P) (completion_worker P) (target_table P) EnvShift [E;F]
 (worker_cover G P HM) (reflexive G _) (original_model G P HM) (original_model G P HM) (worker_model G P HM) (target_model G P HM) HF).
Defined.
Definition mapped_shift G P d E M N (HM:derives G (conditions P)) (HF:derives G (mapped P d E M))
 (HN:derives G (mapped P (Succ d) E N)) : derives G (envshift P M N).
Proof. apply (export_shift G P M N HM).
 exact (ArithmeticOffsetEnvironmentCoherence.adjacent G (offset_parameters P) E d M N (offset_conditions G P HM) (offset_shift_cover G P HM) HF HN). Defined.
End ArithmeticIteratedEnvironmentSuccessorSyntax.
Print Assumptions ArithmeticIteratedEnvironmentSuccessorSyntax.mapped_shift.
