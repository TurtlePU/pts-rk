(** Recover the actual worker rank from the original raw lambda or conversion
    node below application and application congruence. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticWorkerBodyRows ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax ArithmeticNumeralDeductions ArithmeticProductComparison.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticSourcePacketAccess ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImageContext ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLeafBudget ArithmeticNaturalHeadRecovery ArithmeticNaturalFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowLeaves ArithmeticSourceStructuralRules ArithmeticSourcePacketIntroduction ArithmeticSourceTreeInduction ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBottomReadback ArithmeticSourceJudgmentFields ArithmeticSourceRootReserve.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomObservation ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomModels ArithmeticSourceModelWitnesses ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLocations ArithmeticSourceBinderSchedule.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageConstruction ArithmeticAdditionAssociativity ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticGroundHornSyntax ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceApplicationCases
 ArithmeticTypedSourceSuppliedApplication ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourceImageContext
 ArithmeticSourceCommonImages ArithmeticTypedSingleSetup ArithmeticSourceLeafRules ArithmeticSourceStructuralRules.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceFunctionHeads ArithmeticTypedLiftSetup ArithmeticTypedSourceBinderPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGradeOrigins ArithmeticTypingFunctionality ArithmeticNumericFiniteModel ArithmeticTypedSourceSuppliedBeta ArithmeticRigidReadback.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationGrade.
Module ArithmeticTypedSourceLiteralGrade.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Local Abbreviation fs:=(nat->term).
Inductive origin:=lambda_type | lambda_equal | convert_type | convert_equal.
Definition id k:=match k with lambda_type=>5|lambda_equal=>13|convert_type=>7|convert_equal=>15 end.
Definition cl k:=match k with lambda_type=>ArithmeticCheckerRules.rule_lambda|lambda_equal=>ArithmeticCheckerRules.rule_lambda_equality|
 convert_type=>ArithmeticCheckerRules.rule_conversion|convert_equal=>ArithmeticCheckerRules.rule_equality_conversion end.
Definition args k (x:fs):=match k with
 |lambda_type=>[x 0;x 1;x 4;x 5;x 6;x 7;x 8]
 |lambda_equal=>[x 0;x 1;x 4;x 5;x 6;x 7;x 8;x 9;x 10]
 |convert_type=>[x 0;x 1;x 4;x 5;x 6;x 7]
 |convert_equal=>[x 0;x 1;x 4;x 5;x 6;x 7;x 8] end.
Definition code k x:=pair_term (nc (id k)) (codes (args k x)).
Definition annotation k (x:fs):=match k with lambda_type|lambda_equal=>x 4|convert_type=>x 6|convert_equal=>x 7 end.
Definition grade k (x:fs):=match k with lambda_type=>x 7|lambda_equal=>x 9|convert_type=>x 7|convert_equal=>x 8 end.
Definition grade_slot k:=match k with lambda_type=>5|lambda_equal=>7|convert_type=>5|convert_equal=>6 end.
Definition labels k (x:fs):=let z:=x 0 in let C:=x 1 in
 match k with
 |lambda_type=>[tj z C (x 4) (sort (x 7));tj (x 3) (ext C (x 4)) (x 5) (sort (x 8));tj (x 3) (ext C (x 4)) (x 6) (x 5)]
 |lambda_equal=>[ej z C (x 4) (x 5) (sort (x 9));ej (x 3) (ext C (x 4)) (x 7) (x 8) (x 6);tj (x 3) (ext C (x 4)) (x 6) (sort (x 10))]
 |convert_type=>[tj z C (x 4) (x 5);ej z C (x 5) (x 6) (sort (x 7))]
 |convert_equal=>[ej z C (x 4) (x 5) (x 6);ej z C (x 6) (x 7) (sort (x 8))] end.
Definition judgment k (x:fs):=let z:=x 0 in let C:=x 1 in match k with
 |lambda_type=>tj z C (binary TLam (x 4) (x 6)) (pi (x 4) (x 5))
 |lambda_equal=>ej z C (binary TLam (x 4) (x 7)) (binary TLam (x 5) (x 8)) (pi (x 4) (x 6))
 |convert_type=>tj z C (x 4) (x 6)|convert_equal=>ej z C (x 4) (x 5) (x 7) end.
Lemma source_exact k x:subst_term x (head (cl k))=invoke Rule [code k x;judgment k x;codes (labels k x)].
Proof. destruct k;reflexivity. Qed.
Definition grade_below G k x j cs y d (E:derives G (Eq (pair_term j (pair_term (code k x) cs)) y)) (B:derives G (Le y d)):
 derives G (Le (grade k x) d).
Proof.
 eapply transitive;[|exact B];eapply right_equality;[exact E|].
 eapply transitive;[|apply forget_successor,ArithmeticPairDeductions.right_bound].
 eapply transitive;[|apply forget_successor,ArithmeticPairDeductions.left_bound].
 eapply transitive;[|apply forget_successor,ArithmeticPairDeductions.right_bound].
 pose proof (ArithmeticTypedSourceGradeOrigins.code_field (args k x) (grade_slot k) G) as L.
 destruct k;apply forget_successor;apply L;cbn;lia.
Defined.
Theorem recover G k (x e:fs) first mid P c y cs d (p w:fs) q
 (DOMAIN:p 6=annotation k x)
 (M:derives G (conditions P)) (MR:ArithmeticSourceTreeInduction.certificate G e) (H:derives G (ArithmeticTypedSourceApplicationCases.data P p q w))
 (COV:derives G (ArithmeticTypedSourceTransfer.includes (ArithmeticSourceLocations.at_model mid) P))
 (PR:derives G (before (property ArithmeticSourcePacketWindow.template e) c))
 (DC:derives G (Le d c)) (YD:derives G (Le y d))
 (E:derives G (Eq (pair_term (judgment k x) (pair_term (code k x) cs)) y))
 (CH:derives G (fact (e 1) (Succ (e 0)) Children [cs;codes (labels k x)]))
 (SG:derives G (ArithmeticSourceLocations.supplied e)) (FI:derives G (ArithmeticSourceLocations.begins e first))
 (MI:derives G (ArithmeticSourceLocations.ends e mid))
 (DIST:derives G (Le (Add (ArithmeticSourceLocations.index first) d) (ArithmeticSourceLocations.index mid)))
 (PX:derives G (And (fact (e 1) (Succ (e 0)) Natural [x 0;p 0]) (ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (ArithmeticSourceLocations.at_model first) (p 0) (x 1) (p 1))))
 (BN:derives G (Le (p 0) (e 2))) (BD:derives G (Le (p 1) (e 2))) : derives G (Le (w 15) d).
Proof.
 eapply transitive;[|exact (grade_below G k x _ cs y d E YD)].
 eapply ArithmeticTypedSourceApplicationGrade.from_packet;[exact M|exact H|].
 eapply ArithmeticTypedSourceImageContext.packet_up;[exact COV|];rewrite DOMAIN.
 assert (L:derives G (Le cs d)) by (eapply transitive;[eapply ArithmeticSourceTreeInduction.children_below;exact E|exact YD]).
 pose proof (from_children (length (labels k x)) G ArithmeticSourcePacketWindow.template e d cs (labels k x) eq_refl MR
 (ArithmeticSourceTreeInduction.restrict_before _ _ _ _ DC PR) L CH) as K.
 destruct k;cbn [annotation grade labels forest] in *.
 - eapply (ArithmeticSourceLocations.infer G false e first mid (x 0) (x 1) (x 4) (x 4) (sort (x 7)) d);[eapply and_left;exact K|exact SG|exact FI|exact MI|exact DIST|exact PX|exact BN|exact BD].
 - apply (ArithmeticSourceCommonImages.left_packet _ _ _ _ _ (x 5));eapply (ArithmeticSourceLocations.infer G true e first mid (x 0) (x 1) (x 4) (x 5) (sort (x 9)) d);[eapply and_left;exact K|exact SG|exact FI|exact MI|exact DIST|exact PX|exact BN|exact BD].
 - apply (ArithmeticSourceCommonImages.left_packet _ _ _ _ _ (x 5)),ArithmeticSourceEqualityPackets.symmetric;eapply (ArithmeticSourceLocations.infer G true e first mid (x 0) (x 1) (x 5) (x 6) (sort (x 7)) d);[eapply and_left;eapply and_right;exact K|exact SG|exact FI|exact MI|exact DIST|exact PX|exact BN|exact BD].
 - apply (ArithmeticSourceCommonImages.left_packet _ _ _ _ _ (x 6)),ArithmeticSourceEqualityPackets.symmetric;eapply (ArithmeticSourceLocations.infer G true e first mid (x 0) (x 1) (x 6) (x 7) (sort (x 8)) d);[eapply and_left;eapply and_right;exact K|exact SG|exact FI|exact MI|exact DIST|exact PX|exact BN|exact BD].
Qed.
End ArithmeticTypedSourceLiteralGrade.
Print Assumptions ArithmeticTypedSourceLiteralGrade.recover.
