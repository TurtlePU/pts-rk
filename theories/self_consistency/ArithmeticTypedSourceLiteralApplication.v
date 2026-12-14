(** Discharge the deduction-tree branches for application and its congruence
    against one uniform finite-worker support obligation. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceApplicationCases
 ArithmeticTypedSourceSuppliedApplication ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourceImageContext
 ArithmeticSourceCommonImages ArithmeticTypedSingleSetup ArithmeticSourceLeafRules ArithmeticSourceStructuralRules.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceApplicationWindow ArithmeticSourcePacketIntroduction ArithmeticSourcePremiseInduction.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets.
Module ArithmeticTypedSourceLiteralApplication.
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
Definition within G b (e a:fs) c d r z C f f2 u u2 A B s
 (WORK:ArithmeticTypedSourceApplicationWindow.work) (M:ArithmeticSourceTreeInduction.certificate G e) (RM:derives G (ArithmeticSourceStageConstruction.room e)) (Sg:derives G (ArithmeticSourcePacketWindow.stage e a))
 (FIELDS:ArithmeticSourcePacketAccess.bound_fields G e a) (WALL:derives G (Le (Add (a 0) c) (a 1)))
 (CAP:derives G (Le (Add d (ArithmeticTypedSourceApplicationReserve.reserve r d)) c))
 (SUB:derives G (fact (e 1) (Succ (e 0)) Substitute [Zero;u;B;s]))
 (R0:derives G (Eq (ArithmeticTypedSourceApplicationWindow.rule_code b z C f f2 u u2 A B) r))
 (PARENT:derives G (source e c (ArithmeticSourcePacketAccess.claim b z C (binary TApp f u) (binary TApp f2 u2) s)))
 (HF:derives G (child ArithmeticSourcePacketWindow.template e d (ArithmeticSourcePacketAccess.claim b z C f f2 (pi A B))))
 (HU:derives G (child ArithmeticSourcePacketWindow.template e d (ArithmeticSourcePacketAccess.claim b z C u u2 A)))
 (PX:derives G (ArithmeticSourcePacketAccess.prefix e a z C)):
 derives G (ArithmeticSourcePacketAccess.value b (ArithmeticSourcePacketWindow.output a) (a 14) (a 15) (binary TApp f u) (binary TApp f2 u2) s).
Proof.
 pose proof (ArithmeticSourceLocations.input_at G e a c Sg FIELDS WALL) as FIRST;pose proof (ArithmeticSourceLocations.output_at G e a Sg FIELDS) as LAST.
 pose proof (and_left _ _ _ Sg) as SG.
 assert (SUF:derives G (Le (Add (ArithmeticTypedSourceApplicationWindow.child_end (a 0) d) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (a 1))).
 { exact (ArithmeticTypedSourceApplicationWindow.capacity G r d c (a 0) (a 1) CAP WALL). }
 assert (LH:derives G (Le (ArithmeticTypedSourceApplicationWindow.child_end (a 0) d) (e 3))).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|];eapply transitive;[exact SUF|eapply and_left;eapply and_right;exact Sg]. }
 eapply (ArithmeticSourceStageSelection.choose G e (a 0) (ArithmeticTypedSourceApplicationWindow.child_end (a 0) d) (a 2) _ SG RM (ArithmeticAdditionCancellation.extend_right G (a 0) d) LH).
 - eapply and_left;do 4 eapply and_right;exact Sg.
 - eapply and_left;do 2 eapply and_right;exact Sg.
 - intros K rho mid move IDX MID.
   pose proof (move _ M) as MM;rewrite model_rename in MM.
   pose proof (move _ RM) as RR0;rewrite ArithmeticSourceStageConstruction.room_rename in RR0.
   pose proof (move _ SG) as SS;change (derives K (rename_formula rho (ArithmeticSourceLocations.supplied e))) in SS;rewrite ArithmeticSourceLocations.supplied_rename in SS.
   pose proof (move _ FIRST) as FF;rewrite ArithmeticSourceLocations.begins_rename in FF.
   pose proof (move _ LAST) as LL;rewrite ArithmeticSourceLocations.ends_rename in LL.
   pose proof (move _ SUB) as SSU;rewrite fact_rename in SSU.
   pose proof (move _ R0) as CODE;cbn [rename_formula] in CODE;rewrite ArithmeticTypedSourceApplicationWindow.rule_code_rename in CODE.
   pose proof (move _ PARENT) as PAR;rewrite source_rename,ArithmeticSourcePacketAccess.claim_rename,!binary_rename in PAR.
   pose proof (move _ HF) as FI;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename in FI;unfold pi in FI;rewrite binary_rename in FI.
   pose proof (move _ HU) as UI;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename in UI.
   pose proof (move _ PX) as FP;rewrite ArithmeticSourcePacketAccess.prefix_rename in FP.
   rewrite ArithmeticSourcePacketAccess.value_rename,!binary_rename,ArithmeticSourcePacketWindow.output_rename.
   eapply (ArithmeticTypedSourceApplicationWindow.at_middle K b (acted rho e) (ArithmeticSourceLocations.moved rho (ArithmeticSourceLocations.prior a)) mid (ArithmeticSourceLocations.moved rho (ArithmeticSourceLocations.later a)) (rename_term rho (a 0))
    (rename_term rho d) (rename_term rho c) (rename_term rho r) (rename_term rho (a 14)) (rename_term rho (a 15)) (rename_term rho z) (rename_term rho C)
    (rename_term rho f) (rename_term rho f2) (rename_term rho u) (rename_term rho u2) (rename_term rho A) (rename_term rho B) (rename_term rho s)).
   + exact WORK.
   + exact MM.
   + exact RR0.
   + exact SS.
   + exact FF.
   + exact MID.
   + exact LL.
   + apply eq_reflexivity.
   + rewrite IDX;apply eq_reflexivity.
   + exact (move _ WALL).
   + rewrite IDX;exact (move _ SUF).
   + exact SSU.
   + exact CODE.
   + exact PAR.
   + exact FI.
   + exact UI.
   + exact FP.
   + exact (move _ (FIELDS 14 ltac:(lia))).
   + exact (move _ (FIELDS 15 ltac:(lia))).
Defined.
Definition covered G b (e:fs) c d r z C f f2 u u2 A B s
 (WORK:ArithmeticTypedSourceApplicationWindow.work) (M:ArithmeticSourceTreeInduction.certificate G e) (RM:derives G (ArithmeticSourceStageConstruction.room e)) (CAP:derives G (Le (Add d (ArithmeticTypedSourceApplicationReserve.reserve r d)) c))
 (SUB:derives G (fact (e 1) (Succ (e 0)) Substitute [Zero;u;B;s]))
 (R0:derives G (Eq (ArithmeticTypedSourceApplicationWindow.rule_code b z C f f2 u u2 A B) r))
 (PARENT:derives G (source e c (ArithmeticSourcePacketAccess.claim b z C (binary TApp f u) (binary TApp f2 u2) s)))
 (HF:derives G (child ArithmeticSourcePacketWindow.template e d (ArithmeticSourcePacketAccess.claim b z C f f2 (pi A B))))
 (HU:derives G (child ArithmeticSourcePacketWindow.template e d (ArithmeticSourcePacketAccess.claim b z C u u2 A))):derives G
 (ArithmeticSourcePacketWindow.covered e c (ArithmeticSourcePacketAccess.claim b z C (binary TApp f u) (binary TApp f2 u2) s)).
Proof.
 apply (ArithmeticSourcePacketIntroduction.close _ b);intros K rho a move FIELDS WALL SG PX.
 pose proof (move _ M) as MM;rewrite model_rename in MM.
 pose proof (move _ RM) as ROOM;rewrite ArithmeticSourceStageConstruction.room_rename in ROOM.
 pose proof (move _ SUB) as SS;rewrite fact_rename in SS.
 pose proof (move _ R0) as CODE;cbn [rename_formula] in CODE;rewrite ArithmeticTypedSourceApplicationWindow.rule_code_rename in CODE.
 pose proof (move _ PARENT) as PAR;rewrite source_rename,ArithmeticSourcePacketAccess.claim_rename,!binary_rename in PAR.
 pose proof (move _ HF) as PF;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename in PF;unfold pi in PF;rewrite binary_rename in PF.
 pose proof (move _ HU) as PU;rewrite child_rename,ArithmeticSourcePacketAccess.claim_rename in PU.
 rewrite !binary_rename;eapply (within K b (acted rho e) a (rename_term rho c) (rename_term rho d) (rename_term rho r));[exact WORK|exact MM|exact ROOM|exact SG|exact FIELDS|exact WALL|exact (move _ CAP)|exact SS|exact CODE|exact PAR|exact PF|exact PU|exact PX].
Defined.
Theorem rule_application (WORK:ArithmeticTypedSourceApplicationWindow.work):ArithmeticSourceTreeInduction.local ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient ArithmeticCheckerRules.rule_application (fst (snd (snd (snd (snd (snd (snd ArithmeticSourceTreeInduction.all_layouts))))))).
Proof.
 intros G e c cs AM M E0 TR CH T V K;rewrite ArithmeticSourcePacketWindow.template_exact.
 eapply (covered G false e c cs _ (Var 0) (Var 1) (Var 6) (Var 6) (Var 7) (Var 7) (Var 4) (Var 5) (Var 8)).
 - exact WORK.
 - exact M.
 - exact (ArithmeticTypedSourceApplicationWindow.source_room G e AM).
 - eapply ArithmeticTypedSourceApplicationReserve.parent;[exact E0|apply ArithmeticTypedSourceApplicationReserve.rule].
 - eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application Substitute [Zero;Var 7;Var 5;Var 8] 6);[cbn;lia|reflexivity|exact V].
 - apply eq_reflexivity.
 - exact TR.
 - eapply and_left;exact K.
 - eapply and_left;eapply and_right;exact K.
Qed.
Theorem rule_application_equality (WORK:ArithmeticTypedSourceApplicationWindow.work):ArithmeticSourceTreeInduction.local ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient ArithmeticCheckerRules.rule_application_equality (fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd ArithmeticSourceTreeInduction.all_layouts))))))))))))))).
Proof.
 intros G e c cs AM M E0 TR CH T V K;rewrite ArithmeticSourcePacketWindow.template_exact.
 eapply (covered G true e c cs _ (Var 0) (Var 1) (Var 6) (Var 7) (Var 8) (Var 9) (Var 4) (Var 5) (Var 10)).
 - exact WORK.
 - exact M.
 - exact (ArithmeticTypedSourceApplicationWindow.source_room G e AM).
 - eapply ArithmeticTypedSourceApplicationReserve.parent;[exact E0|apply ArithmeticTypedSourceApplicationReserve.rule].
 - eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_application_equality Substitute [Zero;Var 8;Var 5;Var 10] 8);[cbn;lia|reflexivity|exact V].
 - apply eq_reflexivity.
 - exact TR.
 - eapply and_left;exact K.
 - eapply and_left;eapply and_right;exact K.
Qed.
End ArithmeticTypedSourceLiteralApplication.
Print Assumptions ArithmeticTypedSourceLiteralApplication.rule_application.
Print Assumptions ArithmeticTypedSourceLiteralApplication.rule_application_equality.
