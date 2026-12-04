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
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryBounds ArithmeticReadbackModelRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryInitial ArithmeticTermNodesTotality
 ArithmeticTermNodesSyntax ArithmeticModelTelescope ArithmeticRelativeModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticConstructedRawWeak ArithmeticRawWeakModelSyntax
 ArithmeticRawWeakSyntax ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax
 ArithmeticRawReplacementProgram ArithmeticRawInterchangeModelSyntax ArithmeticRawWeakSetup.
Module ArithmeticRecoveredRawWeak.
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
Definition original_capacity L:=Add (ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit (Succ L))) (ArithmeticSubstitutionModelRecovery.size L).
Definition normal_capacity L D:=Add (ArithmeticShapeModelRecovery.limit D) (query WeakTarget [L;L;D;L]).
Lemma original_capacity_rename L f : rename_term f (original_capacity L)=original_capacity (rename_term f L).
Proof. unfold original_capacity;cbn [rename_term];rewrite ArithmeticScopeModelRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticSubstitutionModelRecovery.size_rename;reflexivity. Qed.
Lemma normal_capacity_rename L D f : rename_term f (normal_capacity L D)=normal_capacity (rename_term f L) (rename_term f D).
Proof. unfold normal_capacity,query;cbn [rename_term];rewrite ArithmeticShapeModelRecovery.limit_rename,invoke_rename;reflexivity. Qed.
Definition recover_fact G B R V T W U Z Q L D n t d v
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (original_capacity L) W)) (CZ:derives G (Le (normal_capacity L D) Z))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [n;t;d;v]))
 (HN:derives G (Le n L)) (HT:derives G (Le t L)) (HD:derives G (Le d D)) (HV:derives G (Le v L)) : derives G
 (ArithmeticNormalizedFacts.fact Q (Succ Z) WeakTarget [n;t;d;v]).
Proof.
 eapply (ArithmeticWeakTargetModelRecovery.recover G B R V T W U Z Q L D n t d v);[|exact HF|].
 - apply and_intro;[exact MR|apply and_intro;[exact MT|apply and_intro;[exact MU|apply and_intro;[exact MQ|]]]].
   apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact CW]|].
   apply and_intro;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact CW]|].
   apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact CZ]|].
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact CZ].
 - apply and_intro;[exact HN|apply and_intro;[exact HT|apply and_intro;[exact HD|exact HV]]].
Defined.
Definition from_point G P A R N S M W U Z Q L D n k E t d s x y
 (HP:derives G (ArithmeticRawWeakModelSyntax.point P A R N S M))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (original_capacity L) W))
 (CZ:derives G (Le (normal_capacity L D) Z))
 (HE:derives G (ArithmeticRawReplacementTotalSyntax.base_scoped P n k E))
 (HS:derives G (ArithmeticNormalizedFacts.fact N (Succ A) WeakTarget [k;t;d;s]))
 (HA:derives G (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table P) (Succ (ArithmeticRawReplacementTotalSetup.bound P)) ArithmeticRawReplacementProgram.Replace [n;E;t;x]))
 (HB:derives G (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table P) (Succ (ArithmeticRawReplacementTotalSetup.bound P)) ArithmeticRawReplacementProgram.Replace [n;E;s;y]))
 (BN:derives G (Le n L))
 (BT:derives G (Le x L))
 (BD:derives G (Le d D))
 (BV:derives G (Le y L))
 : derives G (ArithmeticNormalizedFacts.fact Q (Succ Z) WeakTarget [n;x;d;y]).
Proof.
 pose proof (and_left _ _ _ HP) as MS.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as MM.
 pose proof (all_elim G _ t (and_right _ _ _ (and_right _ _ _ HP))) as LL.
 rewrite ArithmeticRawWeakSyntax.property_inst in LL.
 pose proof (ArithmeticRawWeakSyntax.use_at G (ArithmeticRawWeakModelSyntax.instance P A R N S M) t n k E d s x y LL HE HS HA HB) as HF.
 exact (recover_fact G (ArithmeticRawInterchangeModelSyntax.completion_size P) S (ArithmeticRawWeakModelSyntax.size P) M W U Z Q L D n x d y MS MM MU MQ CW CZ HF BN BT BD BV).
Defined.
Definition transport G P A R N W U Z Q L D n k E t d s x y
 (MP:derives G (ArithmeticRawReplacementTotalSetup.conditions P))
 (MR:derives G (model A R (Succ A)))
 (MN:derives G (ArithmeticNormalizedFacts.model A R (Succ A) N (Succ A)))
 (CA:derives G (Le A (ArithmeticRawReplacementTotalSetup.source_bound P)))
 (CS:derives G (Le (invoke Scope [A;A]) (ArithmeticRawReplacementTotalSetup.source_bound P)))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (original_capacity L) W))
 (CZ:derives G (Le (normal_capacity L D) Z))
 (HE:derives G (ArithmeticRawReplacementTotalSyntax.base_scoped P n k E))
 (HS:derives G (ArithmeticNormalizedFacts.fact N (Succ A) WeakTarget [k;t;d;s]))
 (HA:derives G (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table P) (Succ (ArithmeticRawReplacementTotalSetup.bound P)) ArithmeticRawReplacementProgram.Replace [n;E;t;x]))
 (HB:derives G (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table P) (Succ (ArithmeticRawReplacementTotalSetup.bound P)) ArithmeticRawReplacementProgram.Replace [n;E;s;y]))
 (BN:derives G (Le n L))
 (BT:derives G (Le x L))
 (BD:derives G (Le d D))
 (BV:derives G (Le y L))
 : derives G (ArithmeticNormalizedFacts.fact Q (Succ Z) WeakTarget [n;x;d;y]).
Proof.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ MU) as PMU;unfold raise in PMU;cbn [rename_formula] in PMU;rewrite model_rename in PMU;cbn [rename_term map] in PMU;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PMU.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ MQ) as PMQ;unfold raise in PMQ;cbn [rename_formula] in PMQ;rewrite ArithmeticNormalizedFacts.model_rename in PMQ;cbn [rename_term map] in PMQ;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PMQ.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ CW) as PCW;unfold raise in PCW;cbn [rename_formula] in PCW;rewrite original_capacity_rename in PCW;cbn [rename_term map] in PCW;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PCW.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ CZ) as PCZ;unfold raise in PCZ;cbn [rename_formula] in PCZ;rewrite normal_capacity_rename in PCZ;cbn [rename_term map] in PCZ;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PCZ.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ HE) as PHE;unfold raise in PHE;cbn [rename_formula] in PHE;rewrite ArithmeticRawReplacementTotalSyntax.base_scoped_rename in PHE;cbn [rename_term map] in PHE;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PHE.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula] in PHS;rewrite ArithmeticNormalizedFacts.fact_rename in PHS;cbn [rename_term map] in PHS;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PHS.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ HA) as PHA;unfold raise in PHA;cbn [rename_formula] in PHA;rewrite ArithmeticRawReplacementProgram.fact_rename in PHA;cbn [rename_term map] in PHA;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PHA.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite ArithmeticRawReplacementProgram.fact_rename in PHB;cbn [rename_term map] in PHB;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PHB.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ BN) as PBN;unfold raise in PBN;cbn [rename_formula] in PBN;cbn [rename_term map] in PBN;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PBN.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ BT) as PBT;unfold raise in PBT;cbn [rename_formula] in PBT;cbn [rename_term map] in PBT;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PBT.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ BD) as PBD;unfold raise in PBD;cbn [rename_formula] in PBD;cbn [rename_term map] in PBD;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PBD.
 pose proof (push 2 (ArithmeticRawWeakModelSyntax.cap P) G _ BV) as PBV;unfold raise in PBV;cbn [rename_formula] in PBV;cbn [rename_term map] in PBV;rewrite ?ArithmeticRawReplacementTotalSetup.bound_rename in PBV.
 pose proof (ArithmeticConstructedRawWeak.construct G P A R N MP MR MN CA CS) as EX.
 unfold ArithmeticRawWeakModelSyntax.package in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;rewrite ArithmeticNormalizedFacts.fact_rename;cbn [map rename_term].
 eapply (from_point _ (ArithmeticRawReplacementTotalSetup.up_parameters 2 P) (up 2 A) (up 2 R) (up 2 N) (Var 1) (Var 0)
 (up 2 W) (up 2 U) (up 2 Z) (up 2 Q) (up 2 L) (up 2 D) (up 2 n) (up 2 k) (up 2 E) (up 2 t) (up 2 d) (up 2 s) (up 2 x) (up 2 y));
 [apply here|relax PMU|relax PMQ|relax PCW|relax PCZ|relax PHE|relax PHS|relax PHA|relax PHB|relax PBN|relax PBT|relax PBD|relax PBV].
Defined.
End ArithmeticRecoveredRawWeak.
Print Assumptions ArithmeticRecoveredRawWeak.recover_fact.
Print Assumptions ArithmeticRecoveredRawWeak.transport.
