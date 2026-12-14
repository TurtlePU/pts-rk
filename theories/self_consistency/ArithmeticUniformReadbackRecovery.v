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
Module ArithmeticUniformReadbackRecovery.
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
Definition counted G B V X D S T H W U Z Q normal n t c v
 (MS:derives G (model (source B X D) S (Succ (source B X D))))
 (MT:derives G (ArithmeticNormalizedFacts.model V S (Succ (source B X D)) T (Succ V)))
 (MH:derives G (ArithmeticTermNodesProgram.model (counts B V X D) H))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (destination X D) W)) (CZ:derives G (Le (ArithmeticReadbackRecoveryBounds.normal X D) Z))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (ArithmeticReadbackFunctionSyntax.op normal) [n;t;c;v]))
 (HN:derives G (Le n X)) (HT:derives G (Le t X)) (HC:derives G (Le c D)) (HV:derives G (Le v X)) : derives G
 (ArithmeticNormalizedFacts.fact Q (Succ Z) (ArithmeticReadbackFunctionSyntax.op normal) [n;t;c;v]).
Proof.
 pose proof (ready G B V X D S T H W U Z Q MS MT MH MU MQ CW CZ) as HM.
 pose proof (ArithmeticReadbackRecoveryInitial.input_scope G B V X D S T H W U Z Q normal n t c v HM HF HN HT) as SC.
 pose proof (ArithmeticTermNodesTotality.total G (source B X D) S (counts B V X D) H n t MS MH (total_count_cover G B V X D) SC) as CT.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename,instance_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticNormalizedFacts.fact_rename in PF;cbn [rename_term map] in PF.
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ Datatypes.S HT) as PT;cbn [rename_formula] in PT.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC.
 pose proof (renaming _ _ Datatypes.S HV) as PV;cbn [rename_formula] in PV.
 eapply ex_elim;[exact CT|].
 unfold shift_formula;rewrite ArithmeticNormalizedFacts.fact_rename;cbn [map rename_term].
 eapply (ArithmeticReadbackRecoveryInitial.recover _ (shift_term B) (shift_term V) (shift_term X) (shift_term D)
 (shift_term S) (shift_term T) (shift_term H) (shift_term W) (shift_term U) (shift_term Z) (shift_term Q)
 normal (shift_term n) (shift_term t) (shift_term c) (shift_term v) (Var 0));
 [apply under;exact PM|apply under;exact PF| |apply under;exact PN|apply under;exact PT|apply under;exact PC|apply under;exact PV|eapply and_left;apply here].
 eapply and_right;eapply and_right;apply here.
Defined.
Import ArithmeticModelTelescope.ArithmeticModelTelescope.
Definition request_at B V X D (f:nat->term) i:=match i with
 | 0=>Original (source B X D)
 | 1=>Normalized V (f 0) (source B X D)
 | _=>Nodes (counts B V X D) end.
Lemma request_rename B V X D f i r : map_request (rename_term r) (request_at B V X D f i)=
 request_at (rename_term r B) (rename_term r V) (rename_term r X) (rename_term r D) (fun k=>rename_term r (f k)) i.
Proof. destruct i as [|[|i]];cbn [request_at map_request];rewrite ?source_rename,?counts_rename;reflexivity. Qed.
Definition row B V X D f i:=And (Le (f i) (storage (request_at B V X D f i))) (certificate (request_at B V X D f i) (f i)).
Definition point B V X D f:=And (row B V X D f 0) (And (row B V X D f 1) (And (row B V X D f 2) (Eq Zero Zero))).
Definition requests B V X D:=map (fun i=>request_at (up i B) (up i V) (up i X) (up i D) (fun k=>Var (i-Datatypes.S k)) i) (seq 0 3).
Lemma requests_length B V X D : length (requests B V X D)=3.
Proof. reflexivity. Qed.
Lemma certificate_exact B V X D : certificates (requests B V X D)=
 point (up 3 B) (up 3 V) (up 3 X) (up 3 D) (fun i=>Var (2-i)).
Proof.
 unfold requests,point;cbn [seq map certificates length].
 unfold raise,shift_term;cbn [rename_formula rename_term];rewrite !storage_rename,!certificate_rename,!request_rename.
 cbn [rename_term];unfold row.
 do 3 (apply f_equal2;[cbn [request_at map_request];repeat progress (cbn [rename_term];rewrite ?source_rename,?counts_rename);unfold up;rewrite !rename_term_comp;reflexivity|]);reflexivity.
Qed.
Definition recover G B R V T X D W U Z Q normal n t c v
 (MR:derives G (model B R (Succ B)))
 (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (destination X D) W)) (CZ:derives G (Le (ArithmeticReadbackRecoveryBounds.normal X D) Z))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (ArithmeticReadbackFunctionSyntax.op normal) [n;t;c;v]))
 (HN:derives G (Le n X)) (HT:derives G (Le t X)) (HC:derives G (Le c D)) (HV:derives G (Le v X)) : derives G
 (ArithmeticNormalizedFacts.fact Q (Succ Z) (ArithmeticReadbackFunctionSyntax.op normal) [n;t;c;v]).
Proof.
 pose proof (ArithmeticModelTelescope.push (requests B V X D) G _ MR) as PMR;rewrite requests_length in PMR;unfold raise in PMR;cbn [rename_formula] in PMR;rewrite model_rename in PMR;cbn [map rename_term] in PMR.
 pose proof (ArithmeticModelTelescope.push (requests B V X D) G _ MT) as PMT;rewrite requests_length in PMT;unfold raise in PMT;cbn [rename_formula] in PMT;rewrite ArithmeticNormalizedFacts.model_rename in PMT;cbn [map rename_term] in PMT.
 pose proof (ArithmeticModelTelescope.push (requests B V X D) G _ MU) as PMU;rewrite requests_length in PMU;unfold raise in PMU;cbn [rename_formula] in PMU;rewrite model_rename in PMU;cbn [map rename_term] in PMU.
 pose proof (ArithmeticModelTelescope.push (requests B V X D) G _ MQ) as PMQ;rewrite requests_length in PMQ;unfold raise in PMQ;cbn [rename_formula] in PMQ;rewrite ArithmeticNormalizedFacts.model_rename in PMQ;cbn [map rename_term] in PMQ.
 pose proof (ArithmeticModelTelescope.push (requests B V X D) G _ CW) as PCW;rewrite requests_length in PCW;unfold raise in PCW;cbn [rename_formula] in PCW;rewrite destination_rename in PCW;cbn [map rename_term] in PCW.
 pose proof (ArithmeticModelTelescope.push (requests B V X D) G _ CZ) as PCZ;rewrite requests_length in PCZ;unfold raise in PCZ;cbn [rename_formula] in PCZ;rewrite normal_rename in PCZ;cbn [map rename_term] in PCZ.
 pose proof (ArithmeticModelTelescope.push (requests B V X D) G _ HF) as PHF;rewrite requests_length in PHF;unfold raise in PHF;cbn [rename_formula] in PHF;rewrite ArithmeticNormalizedFacts.fact_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (ArithmeticModelTelescope.push (requests B V X D) G _ HN) as PHN;rewrite requests_length in PHN;unfold raise in PHN;cbn [rename_formula] in PHN;cbn [map rename_term] in PHN.
 pose proof (ArithmeticModelTelescope.push (requests B V X D) G _ HT) as PHT;rewrite requests_length in PHT;unfold raise in PHT;cbn [rename_formula] in PHT;cbn [map rename_term] in PHT.
 pose proof (ArithmeticModelTelescope.push (requests B V X D) G _ HC) as PHC;rewrite requests_length in PHC;unfold raise in PHC;cbn [rename_formula] in PHC;cbn [map rename_term] in PHC.
 pose proof (ArithmeticModelTelescope.push (requests B V X D) G _ HV) as PHV;rewrite requests_length in PHV;unfold raise in PHV;cbn [rename_formula] in PHV;cbn [map rename_term] in PHV.
 apply (ArithmeticModelTelescope.eliminate (requests B V X D) G _);[|apply ArithmeticModelTelescope.construct].
 rewrite requests_length;unfold raise;rewrite ArithmeticNormalizedFacts.fact_rename;cbn [map rename_term].
 pose proof (ArithmeticModelTelescope.certify (requests B V X D) G) as CP;rewrite certificate_exact in CP.
 pose proof (and_right _ _ _ (and_left _ _ _ CP)) as MS.
 pose proof (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ CP))) as MN.
 pose proof (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ CP)))) as MH.
 cbn [request_at row certificate] in MS,MN,MH.
 assert (RF:derives (context (requests B V X D) G)
 (ArithmeticNormalizedFacts.fact (Var 1) (Succ (up 3 V)) (ArithmeticReadbackFunctionSyntax.op normal) [up 3 n;up 3 t;up 3 c;up 3 v])).
 { eapply ArithmeticRelativeModelCarrier.two_model_fact;
   [apply reflexive|apply source_cover|exact PMR|exact MS|exact PMT|exact MN|exact PHF]. }
 eapply (counted _ (up 3 B) (up 3 V) (up 3 X) (up 3 D) (Var 2) (Var 1) (Var 0)
 (up 3 W) (up 3 U) (up 3 Z) (up 3 Q) normal (up 3 n) (up 3 t) (up 3 c) (up 3 v));
 [exact MS|exact MN|exact MH|exact PMU|exact PMQ|exact PCW|exact PCZ|exact RF|exact PHN|exact PHT|exact PHC|exact PHV].
Defined.
Definition sentence normal:=ArithmeticQuantifierBlocks.alls 14
 (Imp (model (Var 13) (Var 12) (Succ (Var 13)))
 (Imp (ArithmeticNormalizedFacts.model (Var 11) (Var 12) (Succ (Var 13)) (Var 10) (Succ (Var 11)))
 (Imp (model (Var 7) (Var 6) (Succ (Var 7)))
 (Imp (ArithmeticNormalizedFacts.model (Var 5) (Var 6) (Succ (Var 7)) (Var 4) (Succ (Var 5)))
 (Imp (Le (destination (Var 9) (Var 8)) (Var 7))
 (Imp (Le (ArithmeticReadbackRecoveryBounds.normal (Var 9) (Var 8)) (Var 5))
 (Imp (ArithmeticNormalizedFacts.fact (Var 10) (Succ (Var 11)) (ArithmeticReadbackFunctionSyntax.op normal) [Var 3;Var 2;Var 1;Var 0])
 (Imp (Le (Var 3) (Var 9)) (Imp (Le (Var 2) (Var 9)) (Imp (Le (Var 1) (Var 8)) (Imp (Le (Var 0) (Var 9))
 (ArithmeticNormalizedFacts.fact (Var 4) (Succ (Var 5)) (ArithmeticReadbackFunctionSyntax.op normal) [Var 3;Var 2;Var 1;Var 0])))))))))))).
Definition universal normal : derives [] (sentence normal).
Proof. unfold sentence;do 14 apply all_intro;do 11 apply imp_intro.
 eapply (recover _ (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) normal (Var 3) (Var 2) (Var 1) (Var 0));repeat first [apply here|apply under].
Defined.
End ArithmeticUniformReadbackRecovery.
Print Assumptions ArithmeticUniformReadbackRecovery.counted.
Print Assumptions ArithmeticUniformReadbackRecovery.recover.
Print Assumptions ArithmeticUniformReadbackRecovery.universal.
