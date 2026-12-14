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
From PTSrk.SelfConsistency Require Import ArithmeticReadbackShiftModels.
Module ArithmeticUniformReadbackShift.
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
Import ArithmeticReadbackShiftModels.ArithmeticReadbackShiftModels.
Definition from_models G B R V T X D W U Z Q normal n k t d v a b f
 (HP:derives G (point B V f))
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (ArithmeticReadbackRecoveryBounds.destination X D) W))
 (CZ:derives G (Le (ArithmeticReadbackRecoveryBounds.normal X D) Z))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (ArithmeticReadbackFunctionSyntax.op normal) [n;t;d;v]))
 (HA:derives G (fact R (Succ B) Shift [k;t;a]))
 (HB:derives G (fact R (Succ B) Shift [k;v;b]))
 (HK:derives G (Le k n))
 (HN:derives G (Le (Succ n) X))
 (BA:derives G (Le a X))
 (HD:derives G (Le d D))
 (BB:derives G (Le b X))
 : derives G (ArithmeticNormalizedFacts.fact Q (Succ Z) (ArithmeticReadbackFunctionSyntax.op normal) [Succ n;a;d;b]).
Proof.
 pose proof (model_at G B V f 0 ltac:(lia) HP) as M0.
 pose proof (model_at G B V f 1 ltac:(lia) HP) as M1.
 pose proof (model_at G B V f 2 ltac:(lia) HP) as M2.
 pose proof (model_at G B V f 3 ltac:(lia) HP) as M3.
 pose proof (model_at G B V f 4 ltac:(lia) HP) as M4.
 pose proof (model_at G B V f 5 ltac:(lia) HP) as M5.
 pose proof (model_at G B V f 6 ltac:(lia) HP) as M6.
 pose proof (ready G B V f HP) as PM.
 pose proof (ArithmeticRelativeModelCarrier.two_model_fact G V (common B V) B (common B V) R (f 0) T (f 1)
 (ArithmeticReadbackFunctionSyntax.op normal) [n;t;d;v] (normalized_cover G B V) (original_cover G B V) MR M0 MT M1 HF) as RF.
 pose proof (ArithmeticModelCarrier.original_fact G B (insertion B V) R (f 4) Shift [k;t;a] (insertion_cover G B V) MR M4 HA) as RA.
 pose proof (ArithmeticModelCarrier.original_fact G B (insertion B V) R (f 4) Shift [k;v;b] (insertion_cover G B V) MR M4 HB) as RB.
 assert (SH:derives G (ArithmeticNormalizedFacts.fact (f 6) (Succ (normalized B V)) (ArithmeticReadbackFunctionSyntax.op normal) [Succ n;a;d;b])).
 { destruct normal.
 - exact (ArithmeticReadbackShift.readback_transport G ArithmeticReadbackScopeSyntax.NormalRead (instance B V f) n k t d v a b PM HK RF RA RB).
 - exact (ArithmeticReadbackShift.readback_transport G ArithmeticReadbackScopeSyntax.AtomicRead (instance B V f) n k t d v a b PM HK RF RA RB). }
 exact (ArithmeticUniformReadbackRecovery.recover G (output B V) (f 5) (normalized B V) (f 6) X D W U Z Q normal (Succ n) a d b
 M5 M6 MU MQ CW CZ SH HN BA HD BB).
Defined.
Definition transport G B R V T X D W U Z Q normal n k t d v a b
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (ArithmeticReadbackRecoveryBounds.destination X D) W))
 (CZ:derives G (Le (ArithmeticReadbackRecoveryBounds.normal X D) Z))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (ArithmeticReadbackFunctionSyntax.op normal) [n;t;d;v]))
 (HA:derives G (fact R (Succ B) Shift [k;t;a]))
 (HB:derives G (fact R (Succ B) Shift [k;v;b]))
 (HK:derives G (Le k n))
 (HN:derives G (Le (Succ n) X))
 (BA:derives G (Le a X))
 (HD:derives G (Le d D))
 (BB:derives G (Le b X))
 : derives G (ArithmeticNormalizedFacts.fact Q (Succ Z) (ArithmeticReadbackFunctionSyntax.op normal) [Succ n;a;d;b]).
Proof.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ MR) as PMR;rewrite requests_length in PMR;unfold raise in PMR;cbn [rename_formula] in PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ MT) as PMT;rewrite requests_length in PMT;unfold raise in PMT;cbn [rename_formula] in PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [map rename_term] in PMT.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ MU) as PMU;rewrite requests_length in PMU;unfold raise in PMU;cbn [rename_formula] in PMU;rewrite model_rename in PMU;cbn [map rename_term] in PMU.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ MQ) as PMQ;rewrite requests_length in PMQ;unfold raise in PMQ;cbn [rename_formula] in PMQ;rewrite ArithmeticNormalizedFacts.model_rename in PMQ;cbn [map rename_term] in PMQ.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ CW) as PCW;rewrite requests_length in PCW;unfold raise in PCW;cbn [rename_formula] in PCW;rewrite ArithmeticReadbackRecoveryBounds.destination_rename in PCW;cbn [map rename_term] in PCW.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ CZ) as PCZ;rewrite requests_length in PCZ;unfold raise in PCZ;cbn [rename_formula] in PCZ;rewrite ArithmeticReadbackRecoveryBounds.normal_rename in PCZ;cbn [map rename_term] in PCZ.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ HF) as PHF;rewrite requests_length in PHF;unfold raise in PHF;cbn [rename_formula] in PHF;rewrite ArithmeticNormalizedFacts.fact_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ HA) as PHA;rewrite requests_length in PHA;unfold raise in PHA;cbn [rename_formula] in PHA;rewrite fact_rename in PHA;cbn [map rename_term] in PHA.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ HB) as PHB;rewrite requests_length in PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite fact_rename in PHB;cbn [map rename_term] in PHB.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ HK) as PHK;rewrite requests_length in PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ HN) as PHN;rewrite requests_length in PHN;unfold raise in PHN;cbn [rename_formula] in PHN;cbn [map rename_term] in PHN.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ BA) as PBA;rewrite requests_length in PBA;unfold raise in PBA;cbn [rename_formula] in PBA;cbn [map rename_term] in PBA.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ HD) as PHD;rewrite requests_length in PHD;unfold raise in PHD;cbn [rename_formula] in PHD;cbn [map rename_term] in PHD.
 pose proof (ArithmeticModelTelescope.push (requests B V) G _ BB) as PBB;rewrite requests_length in PBB;unfold raise in PBB;cbn [rename_formula] in PBB;cbn [map rename_term] in PBB.
 apply (ArithmeticModelTelescope.eliminate (requests B V) G _);[|apply ArithmeticModelTelescope.construct].
 rewrite requests_length;unfold raise;rewrite ArithmeticNormalizedFacts.fact_rename;cbn [map rename_term].
 pose proof (ArithmeticModelTelescope.certify (requests B V) G) as CP;rewrite certificate_exact in CP.
 eapply (from_models _ (up 7 B) (up 7 R) (up 7 V) (up 7 T) (up 7 X) (up 7 D) (up 7 W) (up 7 U) (up 7 Z) (up 7 Q)
 normal (up 7 n) (up 7 k) (up 7 t) (up 7 d) (up 7 v) (up 7 a) (up 7 b) (fun i=>Var (6-i)));
 [exact CP|exact PMR|exact PMT|exact PMU|exact PMQ|exact PCW|exact PCZ|exact PHF|exact PHA|exact PHB|exact PHK|exact PHN|exact PBA|exact PHD|exact PBB].
Defined.
Definition sentence normal:=ArithmeticQuantifierBlocks.alls 17
 (Imp (model (Var 16) (Var 15) (Succ (Var 16)))
 (Imp (ArithmeticNormalizedFacts.model (Var 14) (Var 15) (Succ (Var 16)) (Var 13) (Succ (Var 14)))
 (Imp (model (Var 10) (Var 9) (Succ (Var 10)))
 (Imp (ArithmeticNormalizedFacts.model (Var 8) (Var 9) (Succ (Var 10)) (Var 7) (Succ (Var 8)))
 (Imp (Le (ArithmeticReadbackRecoveryBounds.destination (Var 12) (Var 11)) (Var 10))
 (Imp (Le (ArithmeticReadbackRecoveryBounds.normal (Var 12) (Var 11)) (Var 8))
 (Imp (ArithmeticNormalizedFacts.fact (Var 13) (Succ (Var 14)) (ArithmeticReadbackFunctionSyntax.op normal) [(Var 6);(Var 4);(Var 3);(Var 2)])
 (Imp (fact (Var 15) (Succ (Var 16)) Shift [(Var 5);(Var 4);(Var 1)])
 (Imp (fact (Var 15) (Succ (Var 16)) Shift [(Var 5);(Var 2);(Var 0)])
 (Imp (Le (Var 5) (Var 6))
 (Imp (Le (Succ (Var 6)) (Var 12))
 (Imp (Le (Var 1) (Var 12))
 (Imp (Le (Var 3) (Var 11))
 (Imp (Le (Var 0) (Var 12))
 (ArithmeticNormalizedFacts.fact (Var 7) (Succ (Var 8)) (ArithmeticReadbackFunctionSyntax.op normal) [Succ (Var 6);(Var 1);(Var 3);(Var 0)]))))))))))))))).
Definition universal normal : derives [] (sentence normal).
Proof. unfold sentence;do 17 apply all_intro;do 14 apply imp_intro.
 eapply (transport _ (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) normal (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));repeat first [apply here|apply under]. Defined.
End ArithmeticUniformReadbackShift.
Print Assumptions ArithmeticUniformReadbackShift.from_models.
Print Assumptions ArithmeticUniformReadbackShift.transport.
Print Assumptions ArithmeticUniformReadbackShift.universal.
