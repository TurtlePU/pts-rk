(** Eliminate every auxiliary model from the counted-path code bound.
+    No successful history, node witness or numerical capacity is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax
 ArithmeticNormalStepProgram ArithmeticNormalNodeEnvelope ArithmeticQuadraticEnvelope
 ArithmeticBoundedTermNodes ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryNodeSyntax
 ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryRows.
From PTSrk.SelfConsistency Require Import ArithmeticUniformNormalCodeStep ArithmeticNormalHistoryNodes ArithmeticPairEnvelope ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryCodes ArithmeticExponentLaws ArithmeticCallEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticScopeModelRecovery ArithmeticNumericEnvelopes ArithmeticWeakTargetNodesSyntax ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticTermNodesProgram ArithmeticNormalizedProgram ArithmeticUniformHistoryCeiling ArithmeticHeadPathHistory ArithmeticHeadPathHistorySyntax ArithmeticHeadPathProgram ArithmeticTermNodesTotality ArithmeticTermNodesSyntax ArithmeticTermNodesBounds ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticNormalizedFacts ArithmeticOriginalModelExistence.
From PTSrk.SelfConsistency Require Import ArithmeticUniformPathEnvelope ArithmeticNormalizedModelExistence.
Module ArithmeticUniformHeadPathBound.

Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax ArithmeticNormalNodeEnvelope.ArithmeticNormalNodeEnvelope.
Import ArithmeticNormalHistoryNodeSyntax.ArithmeticNormalHistoryNodeSyntax.
Import ArithmeticUniformNormalCodeStep.ArithmeticUniformNormalCodeStep.
Import ArithmeticNormalHistoryCodeSyntax.ArithmeticNormalHistoryCodeSyntax.
Import ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticUniformPathEnvelope.ArithmeticUniformPathEnvelope.
Definition after_steps G f U Z J Q
 (HI:derives G (inputs f))
 (MU:derives G (original f U))
 (MZ:derives G (normal f U Z))
 (MJ:derives G (path f Z J))
 (MQ:derives G (steps f Z Q)) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite original_rename in PU.
 pose proof (renaming _ _ Datatypes.S MZ) as PZ;rewrite normal_rename in PZ.
 pose proof (renaming _ _ Datatypes.S MJ) as PJ;rewrite path_rename in PJ.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite steps_rename in PQ.
 pose proof (ArithmeticTermNodesProgram.exists_model G (count_bound (f 0) (f 4) (f 6) (f 7) (f 8))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite count_bound_rename in EX;try idtac.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (ArithmeticUniformPathEnvelope.with_models _ (fun i=>shift_term (f i)) (shift_term U) (shift_term Z) (shift_term J) (shift_term Q) (Var 0));
 [relax PI|relax PU|relax PZ|relax PJ|relax PQ|eapply and_right;apply here].
Defined.
Definition after_path G f U Z J
 (HI:derives G (inputs f))
 (MU:derives G (original f U))
 (MZ:derives G (normal f U Z))
 (MJ:derives G (path f Z J)) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite original_rename in PU.
 pose proof (renaming _ _ Datatypes.S MZ) as PZ;rewrite normal_rename in PZ.
 pose proof (renaming _ _ Datatypes.S MJ) as PJ;rewrite path_rename in PJ.
 pose proof (ArithmeticNormalStepProgram.exists_model G (step_bound (f 4)) Z (Succ (f 2))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite step_bound_rename in EX;try idtac.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_steps _ (fun i=>shift_term (f i)) (shift_term U) (shift_term Z) (shift_term J) (Var 0));
 [relax PI|relax PU|relax PZ|relax PJ|eapply and_right;apply here].
Defined.
Definition after_normal G f U Z
 (HI:derives G (inputs f))
 (MU:derives G (original f U))
 (MZ:derives G (normal f U Z)) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite original_rename in PU.
 pose proof (renaming _ _ Datatypes.S MZ) as PZ;rewrite normal_rename in PZ.
 pose proof (ArithmeticHeadPathProgram.exists_model G (f 4) Z (Succ (f 2))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;try idtac.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_path _ (fun i=>shift_term (f i)) (shift_term U) (shift_term Z) (Var 0));
 [relax PI|relax PU|relax PZ|eapply and_right;apply here].
Defined.
Definition after_original G f U
 (HI:derives G (inputs f))
 (MU:derives G (original f U)) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite original_rename in PU.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (f 2) U (Succ (original_bound (f 0) (f 6) (f 7) (f 8))) (Succ (f 2))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite original_bound_rename in EX;try idtac.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_normal _ (fun i=>shift_term (f i)) (shift_term U) (Var 0));
 [relax PI|relax PU|eapply and_right;apply here].
Defined.
Definition bound G f
 (HI:derives G (inputs f)) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (original_bound (f 0) (f 6) (f 7) (f 8)) (Succ (original_bound (f 0) (f 6) (f 7) (f 8)))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !original_bound_rename in EX;try idtac.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_original _ (fun i=>shift_term (f i))  (Var 0));
 [relax PI|eapply and_right;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 10
 (Imp (inputs (fun i=>Var (9-i))) (output (fun i=>Var (9-i)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 10 apply all_intro;apply imp_intro,bound,here. Defined.
Definition bounded G B R N T P H n t j u
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticHeadPathProgram.fact P H n t j u)) :
 derives G (ArithmeticPairEnvelope.envelope (exponent n t j) u).
Proof.
 eapply (bound G (fun i=>match i with 0=>B|1=>R|2=>N|3=>T|4=>P|5=>H|6=>n|7=>t|8=>j|_=>u end)).
 apply and_intro;[exact MR|apply and_intro;[exact MN|apply and_intro;[exact MH|apply and_intro;[exact HS|exact HF]]]].
Defined.
End ArithmeticUniformHeadPathBound.
Print Assumptions ArithmeticUniformHeadPathBound.closed.
Print Assumptions ArithmeticUniformHeadPathBound.bounded.
