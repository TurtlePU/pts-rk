(** Original seven-clause steps preserve the literal Scope relation in a constructed-capacity target model. Bounded source-code induction discharges beta and every annotated context without assuming native preservation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOriginalStepScopeSyntax ArithmeticOriginalStepScopeCases ArithmeticOriginalStepProgram.
Module ArithmeticOriginalStepScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOriginalStepScopeSyntax.ArithmeticOriginalStepScopeSyntax.
Definition point_step G B R V Q W U t n u (HM:derives G (models B R V Q W U)) (HP:derives G (before (property B R V Q W U) t)) (HS:derives G (fact R (Succ B) Scope [n;t])) (HE:derives G (ArithmeticOriginalStepProgram.fact V Q n t u)) : derives G (fact U (Succ W) Scope [n;u]).
Proof.
 pose proof (output_bound G B R V Q W U n t u HM HS HE) as HB.
 eapply ArithmeticOriginalStepProgram.cases;[|exact (step_model G B R V Q W U HM)|exact HE].
 split;[exact (ArithmeticOriginalStepScopeCases.beta_branch G B R V Q W U n t u HM HS)|].
 split;[exact (ArithmeticOriginalStepScopeCases.node_branch G PiNode true B R V Q W U n t u HM HP HS HB)|].
 split;[exact (ArithmeticOriginalStepScopeCases.node_branch G PiNode false B R V Q W U n t u HM HP HS HB)|].
 split;[exact (ArithmeticOriginalStepScopeCases.node_branch G LamNode true B R V Q W U n t u HM HP HS HB)|].
 split;[exact (ArithmeticOriginalStepScopeCases.node_branch G LamNode false B R V Q W U n t u HM HP HS HB)|].
 split;[exact (ArithmeticOriginalStepScopeCases.node_branch G AppNode true B R V Q W U n t u HM HP HS HB)|].
 split;[exact (ArithmeticOriginalStepScopeCases.node_branch G AppNode false B R V Q W U n t u HM HP HS HB)|exact tt].
Defined.
Definition at_step G B R V Q W U t (HM:derives G (models B R V Q W U)) (HP:derives G (before (property B R V Q W U) t)) : derives G (at_code B R V Q W U t).
Proof.
 pose proof (push 2 (Add B V) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 2 (Add B V) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply (point_step _ (up 2 B) (up 2 R) (up 2 V) (up 2 Q) (up 2 W) (up 2 U) (up 2 t) (Var 1) (Var 0));[relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_scoped G B R V Q W U (HM:derives G (models B R V Q W U)) : derives G (All (property B R V Q W U)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 apply all_intro,imp_intro.
 eapply (at_step _ (shift_term B) (shift_term R) (shift_term V) (shift_term Q) (shift_term W) (shift_term U) (Var 0));[apply under;exact PM|].
 match goal with |-derives ?Ctx _=>refine (eq_rect _ (fun F=>derives Ctx F) _ _ (past_property B R V Q W U)) end;apply here.
Defined.
Definition preserve G B R V Q W U n t u (HM:derives G (models B R V Q W U)) (HS:derives G (fact R (Succ B) Scope [n;t])) (HE:derives G (ArithmeticOriginalStepProgram.fact V Q n t u)) : derives G (fact U (Succ W) Scope [n;u]).
Proof.
 pose proof (all_elim G _ t (all_scoped G B R V Q W U HM)) as HA;rewrite property_inst in HA;exact (use_at G B R V Q W U t n u HA HS HE).
Defined.

End ArithmeticOriginalStepScope.
