(** Recover endpoint Scope in an arbitrary fixed destination from the
+    uniform path bound; every temporary model is eliminated internally. *)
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
Module ArithmeticFixedHeadPathScope.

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
Definition query_bound n t j:=invoke Scope [n;Exp (exponent n t j)].
Definition capacity n t j:=ArithmeticScopeModelRecovery.capacity (query_bound n t j).
Lemma query_bound_rename n t j rho : rename_term rho (query_bound n t j)=
 query_bound (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold query_bound;rewrite invoke_rename;cbn [map rename_term];rewrite exponent_rename;reflexivity. Qed.
Lemma query_bound_subst n t j sigma : subst_term sigma (query_bound n t j)=
 query_bound (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold query_bound;rewrite invoke_subst;cbn [map subst_term];rewrite exponent_subst;reflexivity. Qed.
Lemma capacity_rename n t j rho : rename_term rho (capacity n t j)=
 capacity (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold capacity;rewrite ArithmeticScopeModelRecovery.capacity_rename,query_bound_rename;reflexivity. Qed.
Lemma capacity_subst n t j sigma : subst_term sigma (capacity n t j)=
 capacity (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold capacity;rewrite ArithmeticScopeModelRecovery.capacity_subst,query_bound_subst;reflexivity. Qed.
(** The two additional fields supply an arbitrary fixed destination model. *)
Definition inputs (f:nat->term):=And (ArithmeticUniformPathEnvelope.inputs f)
 (And (model (f 10) (f 11) (Succ (f 10))) (Le (capacity (f 6) (f 7) (f 8)) (f 10))).
Definition output (f:nat->term):=And (ArithmeticUniformPathEnvelope.output f)
 (fact (f 11) (Succ (f 10)) Scope [f 6;f 9]).
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun i=>rename_term rho (f i)).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticUniformPathEnvelope.inputs_rename,model_rename,capacity_rename;reflexivity. Qed.
Lemma output_rename f rho : rename_formula rho (output f)=output (fun i=>rename_term rho (f i)).
Proof. unfold output;cbn [rename_formula];rewrite ArithmeticUniformPathEnvelope.output_rename,fact_rename;reflexivity. Qed.
Definition with_models G f U Z J Q D
 (HI:derives G (inputs f)) (MU:derives G (original f U)) (MZ:derives G (normal f U Z))
 (MJ:derives G (path f Z J)) (MQ:derives G (steps f Z Q)) (MD:derives G (counts f D)) :
 derives G (output f).
Proof.
 pose proof (ArithmeticUniformPathEnvelope.with_scope G f U Z J Q D (and_left _ _ _ HI) MU MZ MJ MQ MD) as HP.
 pose proof (and_right _ _ _ HP) as HE.
 apply and_intro;[exact HE|].
 eapply (ArithmeticScopeModelRecovery.recover G (original_bound (f 0) (f 6) (f 7) (f 8)) U
 (f 10) (f 11) (query_bound (f 6) (f 7) (f 8)) (f 6) (f 9));
 [exact MU|eapply and_left;eapply and_right;exact HI|eapply and_right;eapply and_right;exact HI|eapply and_left;exact HP|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[eapply transitive;[apply extend_right|exact HE]|apply reflexive].
Defined.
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
 eapply (with_models _ (fun i=>shift_term (f i)) (shift_term U) (shift_term Z) (shift_term J) (shift_term Q) (Var 0));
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
Definition sentence:=ArithmeticQuantifierBlocks.alls 12
 (Imp (inputs (fun i=>Var (11-i))) (output (fun i=>Var (11-i)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 12 apply all_intro;apply imp_intro,bound,here. Defined.
End ArithmeticFixedHeadPathScope.
Print Assumptions ArithmeticFixedHeadPathScope.closed.
Print Assumptions ArithmeticFixedHeadPathScope.bound.
