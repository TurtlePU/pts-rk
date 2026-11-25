(** Explicit elementary capacities for full readback recovery. Target
    original/normalized carriers depend only on endpoint and certificate bounds.
    Enlarging the source and its auxiliary count graph does not enter them. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesBounds ArithmeticNumericEnvelopes
 ArithmeticNumericSlack ArithmeticShiftNodesSyntax ArithmeticReadbackRecoverySyntax.
Module ArithmeticReadbackRecoveryBounds.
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
Definition depth X D:=Add X (Succ D).
Lemma depth_rename X D f : rename_term f (depth X D)=depth (rename_term f X) (rename_term f D).
Proof. unfold depth;cbn [rename_term];reflexivity. Qed.
Lemma depth_subst X D f : subst_term f (depth X D)=depth (subst_term f X) (subst_term f D).
Proof. unfold depth;cbn [subst_term];reflexivity. Qed.
Definition nodes X D:=ArithmeticReadbackRawReserve.load (Succ Zero) X (Succ D).
Lemma nodes_rename X D f : rename_term f (nodes X D)=nodes (rename_term f X) (rename_term f D).
Proof. unfold nodes;cbn [rename_term];rewrite ?ArithmeticReadbackRawReserve.load_rename;reflexivity. Qed.
Lemma nodes_subst X D f : subst_term f (nodes X D)=nodes (subst_term f X) (subst_term f D).
Proof. unfold nodes;cbn [subst_term];rewrite ?ArithmeticReadbackRawReserve.load_subst;reflexivity. Qed.
Definition width X D:=Add (depth X D) (Exp (nodes X D)).
Lemma width_rename X D f : rename_term f (width X D)=width (rename_term f X) (rename_term f D).
Proof. unfold width;cbn [rename_term];rewrite ?depth_rename;rewrite ?nodes_rename;reflexivity. Qed.
Lemma width_subst X D f : subst_term f (width X D)=width (subst_term f X) (subst_term f D).
Proof. unfold width;cbn [subst_term];rewrite ?depth_subst;rewrite ?nodes_subst;reflexivity. Qed.
Definition slope X D:=ArithmeticReadbackRawReserve.replacement_rate (ArithmeticSubstitutionCodeSetup.cost (width X D) (Exp (nodes X D))) (Exp (nodes X D)).
Lemma slope_rename X D f : rename_term f (slope X D)=slope (rename_term f X) (rename_term f D).
Proof. unfold slope;cbn [rename_term];rewrite ?ArithmeticReadbackRawReserve.replacement_rate_rename;rewrite ?ArithmeticSubstitutionCodeSetup.cost_rename;rewrite ?width_rename;rewrite ?nodes_rename;reflexivity. Qed.
Lemma slope_subst X D f : subst_term f (slope X D)=slope (subst_term f X) (subst_term f D).
Proof. unfold slope;cbn [subst_term];rewrite ?ArithmeticReadbackRawReserve.replacement_rate_subst;rewrite ?ArithmeticSubstitutionCodeSetup.cost_subst;rewrite ?width_subst;rewrite ?nodes_subst;reflexivity. Qed.
Definition exponent X D:=ArithmeticReadbackRawReserve.load (slope X D) (Succ (ArithmeticNumericEnvelopes.ambient X)) (Succ D).
Lemma exponent_rename X D f : rename_term f (exponent X D)=exponent (rename_term f X) (rename_term f D).
Proof. unfold exponent,ArithmeticNumericEnvelopes.ambient;cbn [rename_term];rewrite ?ArithmeticReadbackRawReserve.load_rename;rewrite ?ArithmeticNumericEnvelopes.exponent_rename;rewrite ?slope_rename;reflexivity. Qed.
Lemma exponent_subst X D f : subst_term f (exponent X D)=exponent (subst_term f X) (subst_term f D).
Proof. unfold exponent,ArithmeticNumericEnvelopes.ambient;cbn [subst_term];rewrite ?ArithmeticReadbackRawReserve.load_subst;rewrite ?ArithmeticNumericEnvelopes.exponent_subst;rewrite ?slope_subst;reflexivity. Qed.
Definition raw X D:=Add (depth X D) (Exp (exponent X D)).
Lemma raw_rename X D f : rename_term f (raw X D)=raw (rename_term f X) (rename_term f D).
Proof. unfold raw;cbn [rename_term];rewrite ?depth_rename;rewrite ?exponent_rename;reflexivity. Qed.
Lemma raw_subst X D f : subst_term f (raw X D)=raw (subst_term f X) (subst_term f D).
Proof. unfold raw;cbn [subst_term];rewrite ?depth_subst;rewrite ?exponent_subst;reflexivity. Qed.
Definition source B X D:=Add B (Add (ArithmeticNumericEnvelopes.head_limit (Add (width X D) (Exp (nodes X D)))) (ArithmeticSubstitutionCodeSetup.scope_head (width X D) (exponent X D))).
Lemma source_rename B X D f : rename_term f (source B X D)=source (rename_term f B) (rename_term f X) (rename_term f D).
Proof. unfold source;cbn [rename_term];rewrite ?ArithmeticNumericEnvelopes.head_limit_rename;rewrite ?ArithmeticSubstitutionCodeSetup.scope_head_rename;rewrite ?width_rename;rewrite ?nodes_rename;rewrite ?exponent_rename;reflexivity. Qed.
Lemma source_subst B X D f : subst_term f (source B X D)=source (subst_term f B) (subst_term f X) (subst_term f D).
Proof. unfold source;cbn [subst_term];rewrite ?ArithmeticNumericEnvelopes.head_limit_subst;rewrite ?ArithmeticSubstitutionCodeSetup.scope_head_subst;rewrite ?width_subst;rewrite ?nodes_subst;rewrite ?exponent_subst;reflexivity. Qed.
Definition destination X D:=Add (ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit (Succ (raw X D)))) (ArithmeticSubstitutionModelRecovery.size (raw X D)).
Lemma destination_rename X D f : rename_term f (destination X D)=destination (rename_term f X) (rename_term f D).
Proof. unfold destination;cbn [rename_term];rewrite ?ArithmeticScopeModelRecovery.capacity_rename;rewrite ?ArithmeticScopeCarrier.scope_limit_rename;rewrite ?ArithmeticSubstitutionModelRecovery.size_rename;rewrite ?raw_rename;reflexivity. Qed.
Lemma destination_subst X D f : subst_term f (destination X D)=destination (subst_term f X) (subst_term f D).
Proof. unfold destination;cbn [subst_term];rewrite ?ArithmeticScopeModelRecovery.capacity_subst;rewrite ?ArithmeticScopeCarrier.scope_limit_subst;rewrite ?ArithmeticSubstitutionModelRecovery.size_subst;rewrite ?raw_subst;reflexivity. Qed.
Definition normal X D:=Add (ArithmeticShapeModelRecovery.limit D) (Add (query WeakTarget [raw X D;raw X D;D;raw X D]) (Add (query ReadN [raw X D;raw X D;D;raw X D]) (query ReadA [raw X D;raw X D;D;raw X D]))).
Lemma normal_rename X D f : rename_term f (normal X D)=normal (rename_term f X) (rename_term f D).
Proof. unfold normal;cbn [rename_term];rewrite ?ArithmeticShapeModelRecovery.limit_rename;unfold query;rewrite ?invoke_rename;cbn [map rename_term];rewrite ?raw_rename;reflexivity. Qed.
Lemma normal_subst X D f : subst_term f (normal X D)=normal (subst_term f X) (subst_term f D).
Proof. unfold normal;cbn [subst_term];rewrite ?ArithmeticShapeModelRecovery.limit_subst;unfold query;rewrite ?invoke_subst;cbn [map subst_term];rewrite ?raw_subst;reflexivity. Qed.
Definition counts B V X D:=Add (ArithmeticTermNodesProgram.query (Add (source B X D) V) (Exp (nodes X D))) (Add (ArithmeticTermNodesBounds.limit (source B X D)) (ArithmeticTermNodesProgram.query (Exp (exponent X D)) (Exp (nodes X D)))).
Lemma counts_rename B V X D f : rename_term f (counts B V X D)=counts (rename_term f B) (rename_term f V) (rename_term f X) (rename_term f D).
Proof. unfold counts;cbn [rename_term];rewrite ?ArithmeticTermNodesRecovery.query_rename;rewrite ?ArithmeticTermNodesBounds.limit_rename;rewrite ?source_rename;rewrite ?nodes_rename;rewrite ?exponent_rename;reflexivity. Qed.
Lemma counts_subst B V X D f : subst_term f (counts B V X D)=counts (subst_term f B) (subst_term f V) (subst_term f X) (subst_term f D).
Proof. unfold counts;cbn [subst_term];rewrite ?ArithmeticTermNodesRecovery.query_subst;rewrite ?ArithmeticTermNodesBounds.limit_subst;rewrite ?source_subst;rewrite ?nodes_subst;rewrite ?exponent_subst;reflexivity. Qed.
Definition instance B V X D S T H W U Z Q:=ReadbackRecoveryParameters
 (source B X D) S V T (counts B V X D) H (counts B V X D) H
 W U Z Q (depth X D) (nodes X D) (exponent X D) D (slope X D).
Lemma instance_rename B V X D S T H W U Z Q f : rename_parameters f (instance B V X D S T H W U Z Q)=instance
 (rename_term f B) (rename_term f V) (rename_term f X) (rename_term f D)
 (rename_term f S) (rename_term f T) (rename_term f H) (rename_term f W) (rename_term f U) (rename_term f Z) (rename_term f Q).
Proof. unfold instance,rename_parameters,map_parameters;cbn [source_bound source_table source_normal_bound source_normal count_aux_bound count_aux count_bound count_table target_bound target_table target_normal_bound target_normal context_limit count_limit code_limit certificate_limit rate];rewrite source_rename,!counts_rename,depth_rename,nodes_rename,exponent_rename,slope_rename;reflexivity. Qed.
Lemma instance_subst B V X D S T H W U Z Q f : subst_parameters f (instance B V X D S T H W U Z Q)=instance
 (subst_term f B) (subst_term f V) (subst_term f X) (subst_term f D)
 (subst_term f S) (subst_term f T) (subst_term f H) (subst_term f W) (subst_term f U) (subst_term f Z) (subst_term f Q).
Proof. unfold instance,subst_parameters,map_parameters;cbn [source_bound source_table source_normal_bound source_normal count_aux_bound count_aux count_bound count_table target_bound target_table target_normal_bound target_normal context_limit count_limit code_limit certificate_limit rate];rewrite source_subst,!counts_subst,depth_subst,nodes_subst,exponent_subst,slope_subst;reflexivity. Qed.
Definition source_cover G B X D : derives G (Le B (source B X D)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition numeral_cover G B X D : derives G (Le (ArithmeticNumericEnvelopes.head_limit (Add (width X D) (Exp (nodes X D)))) (source B X D)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition scope_cover G B X D : derives G (Le (ArithmeticSubstitutionCodeSetup.scope_head (width X D) (exponent X D)) (source B X D)).
Proof. eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition large_count_cover G B V X D : derives G (Le (ArithmeticTermNodesProgram.query (Add (source B X D) V) (Exp (nodes X D))) (counts B V X D)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition small_count_cover G B V X D : derives G (Le (ArithmeticTermNodesProgram.query (Exp (exponent X D)) (Exp (nodes X D))) (counts B V X D)).
Proof. eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition total_count_cover G B V X D : derives G (Le (ArithmeticTermNodesBounds.limit (source B X D)) (counts B V X D)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition weak_cover G X D : derives G (Le (query WeakTarget [raw X D;raw X D;D;raw X D]) (normal X D)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition normal_cover G X D : derives G (Le (query ReadN [raw X D;raw X D;D;raw X D]) (normal X D)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition atomic_cover G X D : derives G (Le (query ReadA [raw X D;raw X D;D;raw X D]) (normal X D)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
 eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition ready G B V X D S T H W U Z Q
 (MS:derives G (model (source B X D) S (Succ (source B X D))))
 (MT:derives G (ArithmeticNormalizedFacts.model V S (Succ (source B X D)) T (Succ V)))
 (MH:derives G (ArithmeticTermNodesProgram.model (counts B V X D) H))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (destination X D) W)) (CZ:derives G (Le (normal X D) Z)) :
 derives G (conditions (instance B V X D S T H W U Z Q)).
Proof.
 apply and_intro.
 - apply and_intro;[|exact MT].
   apply and_intro;[exact MS|apply and_intro;[exact MH|]].
   apply and_intro;[apply numeral_cover|apply and_intro;[apply scope_cover|]].
   eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply ArithmeticAdditionCancellation.extend_right|apply reflexive]|apply large_count_cover].
 - apply and_intro;[exact MH|apply and_intro;[apply large_count_cover|apply and_intro;[apply small_count_cover|]]].
   apply and_intro.
   + apply and_intro;[exact MS|apply and_intro;[exact MT|apply and_intro;[exact MU|apply and_intro;[exact MQ|]]]].
     apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact CW]|].
     apply and_intro;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact CW]|].
     apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact CZ]|].
     eapply transitive;[apply weak_cover|exact CZ].
   + apply and_intro;[eapply transitive;[apply normal_cover|exact CZ]|].
     apply and_intro;[eapply transitive;[apply atomic_cover|exact CZ]|apply reflexive].
Defined.
End ArithmeticReadbackRecoveryBounds.
Print Assumptions ArithmeticReadbackRecoveryBounds.ready.
