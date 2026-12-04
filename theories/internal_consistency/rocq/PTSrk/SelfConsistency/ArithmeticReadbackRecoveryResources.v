(** Preserve the full readback portability invariant through structural
    children and an actual weak step. Binder depth consumes certificate fuel;
    the expansion update constructs its count witness in the fixed raw graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetNodesSyntax
 ArithmeticTermNodesProgram ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticReadbackStepReserve
 ArithmeticRecoveredReadbackStep ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackFunctionSyntax ArithmeticTermNodesRecovery ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetModelRecovery ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySetup ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticTermNodesBounds ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySyntax ArithmeticRawExponentBudget
 ArithmeticAdditionOrder ArithmeticReadbackCountReserve ArithmeticBoundedTermNodes.
Module ArithmeticReadbackRecoveryResources.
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
Import ArithmeticReadbackRecoverySetup.ArithmeticReadbackRecoverySetup
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticReadbackRecoverySyntax.ArithmeticReadbackRecoverySyntax.
Definition reserve_child G r x c d B
 (HD:derives G (Le (Succ d) c)) (HR:derives G (ArithmeticReadbackRawReserve.reserve r x (Succ c) B)) :
 derives G (ArithmeticReadbackRawReserve.reserve r x (Succ d) B).
Proof. eapply transitive;[apply ArithmeticReadbackRawReserve.monotone;[apply reflexive|apply successor_right;exact HD]|exact HR]. Defined.
Definition context_child G n c d (HD:derives G (Le (Succ d) c)) :
 derives G (Le (Add n (Succ d)) (Add n (Succ c))).
Proof. apply ArithmeticAdditionOrder.right_monotone,successor_right;exact HD. Defined.
Definition context_binder G n c d (HD:derives G (Le (Succ d) c)) :
 derives G (Le (Add (Succ n) (Succ d)) (Add n (Succ c))).
Proof.
 eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
 eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|].
 apply successor_monotone,ArithmeticAdditionOrder.right_monotone;exact HD.
Defined.
Definition context_node G q n c d (HD:derives G (Le (Succ d) c)) :
 derives G (Le (Add (ArithmeticBinaryConstructors.next q n) (Succ d)) (Add n (Succ c))).
Proof. destruct q;[apply context_binder|apply context_binder|apply context_child];exact HD. Defined.
Definition child_data G P normal normal' c n t v s a e d n' t' v' s'
 (HI:derives G (data P normal c n t v s a e))
 (HD:derives G (Le (Succ d) c))
 (HC:derives G (Le (Add n' (Succ d)) (Add n (Succ c))))
 (HT:derives G (Le t' t)) (HV:derives G (Le v' v)) (HS:derives G (Le s' s))
 (HF:derives G (read P normal' n' t' d v'))
 (SC:derives G (ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Scope [n';t']))
 (TC:derives G (ArithmeticTermNodesProgram.fact (count_bound P) (count_table P) t' s')) :
 derives G (data P normal' d n' t' v' s' a e).
Proof.
 apply and_intro;[exact HF|apply and_intro;[exact TC|apply and_intro;[exact SC|]]].
 apply and_intro;[eapply transitive;[exact HC|exact (data_context G P normal c n t v s a e HI)]|].
 apply and_intro;[eapply transitive;[exact HS|exact (data_size G P normal c n t v s a e HI)]|].
 apply and_intro;[eapply reserve_child;[exact HD|exact (data_count_reserve G P normal c n t v s a e HI)]|].
 apply and_intro;[eapply reserve_child;[exact HD|exact (data_code_reserve G P normal c n t v s a e HI)]|].
 apply and_intro;[eapply ArithmeticRawExponentBudget.code_smaller;[exact HT|exact (data_input G P normal c n t v s a e HI)]|].
 apply and_intro;[eapply transitive;[exact HV|exact (data_output G P normal c n t v s a e HI)]|].
 eapply transitive;[apply forget_successor;exact HD|exact (data_certificate G P normal c n t v s a e HI)].
Defined.
Definition changed P e s:=ArithmeticSubstitutionCodeSetup.budget (context_count P) (Exp (count_limit P)) e s.
Lemma changed_rename P e s f : rename_term f (changed P e s)=changed (rename_parameters f P) (rename_term f e) (rename_term f s).
Proof. unfold changed;rewrite ArithmeticSubstitutionCodeSetup.budget_rename;reflexivity. Qed.
Lemma changed_subst P e s f : subst_term f (changed P e s)=changed (subst_parameters f P) (subst_term f e) (subst_term f s).
Proof. unfold changed;rewrite ArithmeticSubstitutionCodeSetup.budget_subst;reflexivity. Qed.
Definition updated P q u a e s:=And
 (ArithmeticReadbackCountReserve.result (count_bound P) (count_table P) a (Succ q) (count_limit P) u)
 (ArithmeticReadbackStepReserve.result (rate P) (code_limit P) (changed P e s) (Succ q) u).
Lemma updated_rename P q u a e s f : rename_formula f (updated P q u a e s)=updated
 (rename_parameters f P) (rename_term f q) (rename_term f u) (rename_term f a) (rename_term f e) (rename_term f s).
Proof.
 unfold updated,ArithmeticReadbackCountReserve.result,ArithmeticReadbackCountReserve.next;cbn [rename_formula];
 rewrite ArithmeticReadbackRawReserve.reserve_rename,ArithmeticBoundedTermNodes.entry_rename,ArithmeticReadbackStepReserve.result_rename,changed_rename;reflexivity.
Qed.
Definition weak_update G P normal c n t v s a e d q u
 (HM:derives G (conditions P)) (HI:derives G (data P normal c n t v s a e))
 (HD:derives G (Le (Succ q) c))
 (HF:derives G (ArithmeticWeakTargetModelRecovery.weak (source_normal_bound P) (source_normal P) n t d u)) :
 derives G (updated P q u a e s).
Proof.
 eapply ArithmeticRecoveredReadbackStep.weak_step;
 [exact (code_models G P HM)|exact (count_model G P HM)|exact (large_count_capacity G P HM)|exact (small_count_capacity G P HM)|
 exact (data_count G P normal c n t v s a e HI)|exact (data_scope G P normal c n t v s a e HI)|exact HF| |
 exact (data_size G P normal c n t v s a e HI)|exact (data_count_reserve G P normal c n t v s a e HI)|exact (rate_capacity G P HM)|
 apply successor_monotone;exact HD|exact (data_code_reserve G P normal c n t v s a e HI)|exact (data_input G P normal c n t v s a e HI)].
 apply ArithmeticAdditionOrder.monotone;[exact (context_bound G P normal c n t v s a e HI)|exact (size_bound G P normal c n t v s a e HI)].
Defined.
Definition updated_code G P q u a e s (HU:derives G (updated P q u a e s)) : derives G (Le u (Exp (code_limit P))).
Proof. eapply ArithmeticRecoveredReadbackStep.output_code;exact (and_right _ _ _ HU). Defined.
Definition updated_scope G P n t d u q a e s (HM:derives G (conditions P))
 (HN:derives G (Le n (context_limit P)))
 (HF:derives G (ArithmeticWeakTargetModelRecovery.weak (source_normal_bound P) (source_normal P) n t d u))
 (HU:derives G (updated P q u a e s)) :
 derives G (ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Scope [n;u]).
Proof.
 eapply (scope_endpoint _ _ ArithmeticReadbackScopeSyntax.WeakRead true);
 [exact HM|exact HF|exact HN|exact (updated_code G P q u a e s HU)].
Defined.
End ArithmeticReadbackRecoveryResources.
Print Assumptions ArithmeticReadbackRecoveryResources.child_data.
Print Assumptions ArithmeticReadbackRecoveryResources.weak_update.
