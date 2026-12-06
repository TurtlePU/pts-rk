(** Explicit elementary capacities for full readback recovery. Target
    original/normalized carriers depend only on endpoint and certificate bounds.
    Enlarging the source and its auxiliary count graph does not enter them. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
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
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesBounds ArithmeticNumericEnvelopes
 ArithmeticNumericSlack ArithmeticShiftNodesSyntax ArithmeticReadbackRecoverySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryBounds ArithmeticReadbackModelRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryInitial ArithmeticTermNodesTotality
 ArithmeticTermNodesSyntax ArithmeticModelTelescope ArithmeticRelativeModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticUniformReadbackRecovery ArithmeticReadbackShift
 ArithmeticReadbackShiftSetup ArithmeticReadbackScopeBounds ArithmeticShiftEnvelopes
 ArithmeticSubstitutionTransportCarrier ArithmeticModelCarrier ArithmeticCountedModelSyntax.
Module ArithmeticReadbackShiftModels.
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
Import ArithmeticReadbackRecoveryBounds.ArithmeticReadbackRecoveryBounds.
Import ArithmeticModelTelescope.ArithmeticModelTelescope.
Definition common B V:=Add B V.
Lemma common_rename B V f : rename_term f (common B V)=common (rename_term f B) (rename_term f V).
Proof. unfold common;cbn [rename_term];reflexivity. Qed.
Lemma common_subst B V f : subst_term f (common B V)=common (subst_term f B) (subst_term f V).
Proof. unfold common;cbn [subst_term];reflexivity. Qed.
Definition scopes B V:=ArithmeticReadbackScopeBounds.limit (common B V) (common B V).
Lemma scopes_rename B V f : rename_term f (scopes B V)=scopes (rename_term f B) (rename_term f V).
Proof. unfold scopes;cbn [rename_term];rewrite ?ArithmeticReadbackScopeBounds.limit_rename;rewrite ?common_rename;reflexivity. Qed.
Lemma scopes_subst B V f : subst_term f (scopes B V)=scopes (subst_term f B) (subst_term f V).
Proof. unfold scopes;cbn [subst_term];rewrite ?ArithmeticReadbackScopeBounds.limit_subst;rewrite ?common_subst;reflexivity. Qed.
Definition replacement B V:=ArithmeticScopeCarrier.scope_limit (scopes B V).
Lemma replacement_rename B V f : rename_term f (replacement B V)=replacement (rename_term f B) (rename_term f V).
Proof. unfold replacement;cbn [rename_term];rewrite ?ArithmeticScopeCarrier.scope_limit_rename;rewrite ?scopes_rename;reflexivity. Qed.
Lemma replacement_subst B V f : subst_term f (replacement B V)=replacement (subst_term f B) (subst_term f V).
Proof. unfold replacement;cbn [subst_term];rewrite ?ArithmeticScopeCarrier.scope_limit_subst;rewrite ?scopes_subst;reflexivity. Qed.
Definition insertion B V:=Add B (ArithmeticShiftEnvelopes.limit (replacement B V)).
Lemma insertion_rename B V f : rename_term f (insertion B V)=insertion (rename_term f B) (rename_term f V).
Proof. unfold insertion;cbn [rename_term];rewrite ?ArithmeticShiftEnvelopes.limit_rename;rewrite ?replacement_rename;reflexivity. Qed.
Lemma insertion_subst B V f : subst_term f (insertion B V)=insertion (subst_term f B) (subst_term f V).
Proof. unfold insertion;cbn [subst_term];rewrite ?ArithmeticShiftEnvelopes.limit_subst;rewrite ?replacement_subst;reflexivity. Qed.
Definition output B V:=ArithmeticSubstitutionTransportCarrier.limit (insertion B V).
Lemma output_rename B V f : rename_term f (output B V)=output (rename_term f B) (rename_term f V).
Proof. unfold output;cbn [rename_term];rewrite ?ArithmeticSubstitutionTransportCarrier.limit_rename;rewrite ?insertion_rename;reflexivity. Qed.
Lemma output_subst B V f : subst_term f (output B V)=output (subst_term f B) (subst_term f V).
Proof. unfold output;cbn [subst_term];rewrite ?ArithmeticSubstitutionTransportCarrier.limit_subst;rewrite ?insertion_subst;reflexivity. Qed.
Definition normalized B V:=ArithmeticReadbackShiftSetup.auxiliary_limit (common B V) (insertion B V).
Lemma normalized_rename B V f : rename_term f (normalized B V)=normalized (rename_term f B) (rename_term f V).
Proof. unfold normalized;cbn [rename_term];rewrite ?ArithmeticReadbackShiftSetup.auxiliary_limit_rename;rewrite ?common_rename;rewrite ?insertion_rename;reflexivity. Qed.
Lemma normalized_subst B V f : subst_term f (normalized B V)=normalized (subst_term f B) (subst_term f V).
Proof. unfold normalized;cbn [subst_term];rewrite ?ArithmeticReadbackShiftSetup.auxiliary_limit_subst;rewrite ?common_subst;rewrite ?insertion_subst;reflexivity. Qed.
Definition request_at B V (f:nat->term) i:=match i with
 | 0=>Original (common B V)
 | 1=>Normalized (common B V) (f 0) (common B V)
 | 2=>Original (scopes B V)
 | 3=>Original (replacement B V)
 | 4=>Original (insertion B V)
 | 5=>Original (output B V)
 | _=>Normalized (normalized B V) (f 5) (output B V) end.
Lemma request_rename B V f i r : map_request (rename_term r) (request_at B V f i)=
 request_at (rename_term r B) (rename_term r V) (fun k=>rename_term r (f k)) i.
Proof. do 6 (destruct i as [|i];[cbn [request_at map_request];rewrite ?common_rename,?scopes_rename,?replacement_rename,?insertion_rename,?output_rename,?normalized_rename;reflexivity|]);
 cbn [request_at map_request];rewrite ?output_rename,?normalized_rename;reflexivity. Qed.
Definition row B V f i:=And (Le (f i) (storage (request_at B V f i))) (certificate (request_at B V f i) (f i)).
Definition point B V f:=ArithmeticCountedModelSyntax.conjunction (map (row B V f) (seq 0 7)).
Definition get G B V f i (HI:i<7) (HP:derives G (point B V f)) : derives G (row B V f i).
Proof. eapply (ArithmeticCountedModelSyntax.conjunction_get _ G _ i);[|exact HP].
 rewrite nth_error_map,nth_error_seq;assert (E:Nat.ltb i 7=true) by (apply Nat.ltb_lt;exact HI);rewrite E;reflexivity. Defined.
Definition model_at G B V f i (HI:i<7) (HP:derives G (point B V f)) : derives G (certificate (request_at B V f i) (f i)).
Proof. eapply and_right;exact (get G B V f i HI HP). Defined.
Definition requests B V:=map (fun i=>request_at (up i B) (up i V) (fun k=>Var (i-Datatypes.S k)) i) (seq 0 7).
Lemma requests_length B V : length (requests B V)=7.
Proof. reflexivity. Qed.
Lemma certificate_exact B V : certificates (requests B V)=point (up 7 B) (up 7 V) (fun i=>Var (6-i)).
Proof.
 unfold requests,point;cbn [seq map certificates length ArithmeticCountedModelSyntax.conjunction].
 unfold raise,shift_term;cbn [rename_formula rename_term];rewrite !storage_rename,!certificate_rename,!request_rename.
 cbn [rename_term];unfold row.
 do 7 (apply f_equal2;[cbn [request_at map_request];repeat progress (cbn [rename_term];rewrite ?common_rename,?scopes_rename,?replacement_rename,?insertion_rename,?output_rename,?normalized_rename);unfold up;rewrite !rename_term_comp;reflexivity|]);reflexivity.
Qed.
Definition instance B V f:=ArithmeticReadbackShiftSetup.ReadbackShiftParameters
 (common B V) (f 0) (f 1) (scopes B V) (f 2) (replacement B V) (f 3)
 (insertion B V) (f 4) (output B V) (f 5) (normalized B V) (f 6).
Definition ready G B V f (HP:derives G (point B V f)) : derives G (ArithmeticReadbackShiftSetup.conditions (instance B V f)).
Proof.
 apply and_intro;[exact (model_at G B V f 0 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B V f 1 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B V f 2 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B V f 3 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B V f 4 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B V f 5 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B V f 6 ltac:(lia) HP)|].
 apply and_intro;[apply reflexive|apply and_intro;[apply reflexive|]].
 apply and_intro;[apply ArithmeticDigitBounds.extend_left|].
 apply and_intro;[apply reflexive|apply and_intro;[apply reflexive|apply eq_reflexivity]].
Defined.
Definition original_cover G B V : derives G (Le B (common B V)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition normalized_cover G B V : derives G (Le V (common B V)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition insertion_cover G B V : derives G (Le B (insertion B V)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
End ArithmeticReadbackShiftModels.
Print Assumptions ArithmeticReadbackShiftModels.ready.
