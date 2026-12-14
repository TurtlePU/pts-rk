(** Recover every actual weak target into fixed models using a newly
+    bounded certificate. The old certificate/carriers need no target bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticHeadReadbackEnvelope ArithmeticNeutralReadbackEnvelope ArithmeticQuoteSlack ArithmeticNumeralExponent ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticExponentLaws ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticWeakReadbackConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticWeakPruningBounds.
From PTSrk.SelfConsistency Require Import ArithmeticWeakPruningSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticWeakPruningConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticWeakPruning ArithmeticWeakTargetModelRecovery ArithmeticNormalizedModelExistence.
Module ArithmeticBoundedWeakRecovery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticWeakPruningBounds.ArithmeticWeakPruningBounds.
Import ArithmeticWeakPruningSyntax.ArithmeticWeakPruningSyntax.
Definition with_witness G B R N T W U Z Q A n t u V w
 (HM:derives G (ArithmeticWeakTargetModelRecovery.models B R N T W U Z Q A (data A)))
 (MV:derives G (ArithmeticNormalizedFacts.model (limit A) R (Succ B) V (Succ (limit A))))
 (HB:derives G (fields A n t u))
 (HW:derives G (witness (limit A) V n t u w)) : derives G (result Z Q A n t u).
Proof.
 eapply (introduce G Z Q A n t u w);
 [eapply and_left;eapply and_right;exact HB|eapply and_left;exact HW|].
 eapply ArithmeticWeakTargetModelRecovery.recover.
 - apply and_intro;[exact (ArithmeticWeakTargetModelRecovery.original G B R N T W U Z Q A (data A) HM)|].
   apply and_intro;[exact MV|do 2 eapply and_right;exact HM].
 - eapply and_right;exact HW.
 - apply and_intro;[eapply and_left;exact HB|apply and_intro;[eapply and_left;eapply and_right;exact HB|apply and_intro]].
   + eapply code_bound;[eapply and_left;eapply and_right;exact HB|eapply and_left;exact HW].
   + do 2 eapply and_right;exact HB.
Defined.
Definition with_model G B R N T W U Z Q A n t d u V
 (HM:derives G (ArithmeticWeakTargetModelRecovery.models B R N T W U Z Q A (data A)))
 (HF:derives G (weak N T n t d u)) (HB:derives G (fields A n t u))
 (MV:derives G (ArithmeticNormalizedFacts.model (limit A) R (Succ B) V (Succ (limit A)))) :
 derives G (result Z Q A n t u).
Proof.
 pose proof (ArithmeticWeakPruning.construct G N R (Succ B) T (limit A) V A n t d u
 (ArithmeticWeakTargetModelRecovery.normalized G B R N T W U Z Q A (data A) HM) MV (reflexive G _) HF HB) as EX.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticWeakTargetModelRecovery.models_rename,data_rename in PM.
 pose proof (renaming _ _ Datatypes.S MV) as PV;rewrite ArithmeticNormalizedFacts.model_rename in PV;cbn [rename_term] in PV;rewrite !limit_rename in PV.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite fields_rename in PB.
 unfold result in EX;eapply ex_elim;[exact EX|];unfold shift_formula;rewrite result_rename.
 eapply (with_witness _ (shift_term B) (shift_term R) (shift_term N) (shift_term T) (shift_term W)
 (shift_term U) (shift_term Z) (shift_term Q) (shift_term A) (shift_term n) (shift_term t) (shift_term u) (shift_term V) (Var 0));
 [relax PM|relax PV|relax PB|].
 unfold shift_term;rewrite <-limit_rename;eapply and_right;apply here.
Defined.
Definition recover G B R N T W U Z Q A n t d u
 (HM:derives G (ArithmeticWeakTargetModelRecovery.models B R N T W U Z Q A (data A)))
 (HF:derives G (weak N T n t d u)) (HB:derives G (fields A n t u)) : derives G (result Z Q A n t u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticWeakTargetModelRecovery.models_rename,data_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite weak_rename in PF.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite fields_rename in PB.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (limit A) R (Succ B) (Succ (limit A))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !limit_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite result_rename.
 eapply (with_model _ (shift_term B) (shift_term R) (shift_term N) (shift_term T) (shift_term W)
 (shift_term U) (shift_term Z) (shift_term Q) (shift_term A) (shift_term n) (shift_term t) (shift_term d) (shift_term u) (Var 0));
 [relax PM|relax PF|relax PB|eapply and_right;apply here].
Defined.
Definition original_bound A:=Add
 (ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit (Succ A)))
 (ArithmeticSubstitutionModelRecovery.size A).
Definition normal_bound A:=Add (ArithmeticShapeModelRecovery.limit (data A)) (query WeakTarget [A;A;data A;A]).
Lemma original_bound_rename A rho : rename_term rho (original_bound A)=original_bound (rename_term rho A).
Proof. unfold original_bound;cbn [rename_term];rewrite ArithmeticScopeModelRecovery.capacity_rename,
 ArithmeticScopeCarrier.scope_limit_rename,ArithmeticSubstitutionModelRecovery.size_rename;reflexivity. Qed.
Lemma original_bound_subst A sigma : subst_term sigma (original_bound A)=original_bound (subst_term sigma A).
Proof. unfold original_bound;cbn [subst_term];rewrite ArithmeticScopeModelRecovery.capacity_subst,
 ArithmeticScopeCarrier.scope_limit_subst,ArithmeticSubstitutionModelRecovery.size_subst;reflexivity. Qed.
Lemma normal_bound_rename A rho : rename_term rho (normal_bound A)=normal_bound (rename_term rho A).
Proof. unfold normal_bound,query;cbn [rename_term];rewrite ArithmeticShapeModelRecovery.limit_rename,invoke_rename;
 cbn [map rename_term];rewrite !data_rename;reflexivity. Qed.
Lemma normal_bound_subst A sigma : subst_term sigma (normal_bound A)=normal_bound (subst_term sigma A).
Proof. unfold normal_bound,query;cbn [subst_term];rewrite ArithmeticShapeModelRecovery.limit_subst,invoke_subst;
 cbn [map subst_term];rewrite !data_subst;reflexivity. Qed.
Definition fixed G B R N T W U Z Q A n t d u
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MU:derives G (ArithmeticCheckerFacts.model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (original_bound A) W)) (CZ:derives G (Le (normal_bound A) Z))
 (HF:derives G (weak N T n t d u)) (HB:derives G (fields A n t u)) : derives G (result Z Q A n t u).
Proof.
 eapply recover;[|exact HF|exact HB].
 apply and_intro;[exact MR|apply and_intro;[exact MT|apply and_intro;[exact MU|apply and_intro;[exact MQ|]]]].
 apply and_intro;[eapply transitive;[apply extend_right|exact CW]|].
 apply and_intro;[eapply transitive;[apply extend_left|exact CW]|].
 apply and_intro;[eapply transitive;[apply extend_right|exact CZ]|eapply transitive;[apply extend_left|exact CZ]].
Defined.
Definition inputs (f:nat->term):=And
 (ArithmeticWeakTargetModelRecovery.models (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (data (f 8)))
 (And (weak (f 2) (f 3) (f 9) (f 10) (f 11) (f 12)) (fields (f 8) (f 9) (f 10) (f 12))).
Definition output (f:nat->term):=result (f 6) (f 7) (f 8) (f 9) (f 10) (f 12).
Definition construct G f (HI:derives G (inputs f)) : derives G (output f).
Proof. eapply (recover G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12));
 [eapply and_left;exact HI|eapply and_left;eapply and_right;exact HI|do 2 eapply and_right;exact HI]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 13
 (Imp (inputs (fun i=>Var (12-i))) (output (fun i=>Var (12-i)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 13 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticBoundedWeakRecovery.
Print Assumptions ArithmeticBoundedWeakRecovery.closed.
Print Assumptions ArithmeticBoundedWeakRecovery.fixed.
