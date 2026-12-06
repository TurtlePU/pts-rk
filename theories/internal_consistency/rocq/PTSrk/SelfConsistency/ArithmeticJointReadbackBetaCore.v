(** Identity environments retain scope, exact entry counts and small-mass readbacks. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticMultiplicationOrder.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesProgram.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup ArithmeticReplacementCodeSetup ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticRawReplacementProgram ArithmeticWeakTargetNodesSyntax ArithmeticTermNodesBounds ArithmeticUniformRawReplacement ArithmeticRecoveredRawWeak ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree ArithmeticReadbackSupportAssembly ArithmeticReadbackMassResources ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesProgram ArithmeticReadbackRecursionFuel.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackSetup ArithmeticNaturalTotality ArithmeticReadbackFunctionSyntax ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackData ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticCertificateMassPositive ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticReadbackMassConstructors ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRanges ArithmeticNormalizedInversion ArithmeticCertificateMassViews ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFactTransport ArithmeticTreeDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCountReserve ArithmeticReadbackStepReserve
 ArithmeticWeakTargetCodeSetup ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticWeakTargetCodeEnvelope ArithmeticJointReadbackAtomic ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackUpdates ArithmeticEnvironmentNodesMonotone
 ArithmeticUniformRawTransfer ArithmeticReplacementCodeEnvelope ArithmeticReplacementCodeSyntax
 ArithmeticReplacementCodeReserves ArithmeticShiftNodesSyntax ArithmeticReplacementNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRaw ArithmeticUniformRawWeak
 ArithmeticUniformRawWeakSyntax ArithmeticCountedModelSyntax ArithmeticNumeralDeductions ArithmeticCertificateMassBinaryView.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackExpansion ArithmeticTermNodesViews
 ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticRawExponentBudget ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackStructural ArithmeticJointReadbackReplacementExpansion.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesPreservation.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBinderResources ArithmeticReadbackSupportShiftSetup ArithmeticReadbackSupportShift ArithmeticReadbackSupportLift ArithmeticEnvironmentMapScope ArithmeticReadbackConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackIdentitySyntax ArithmeticJointReadbackBinderSupport ArithmeticJointReadbackBinderInputs ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackIdentityValues ArithmeticJointReadbackIdentity ArithmeticScopedNodeWitness.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaEnvironment ArithmeticQuoteSlack ArithmeticRawSingleSubstitution ArithmeticHereditaryCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaPreparation.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaInputs ArithmeticJointReadbackBetaResult.
Module ArithmeticJointReadbackBetaCore.
Import ArithmeticPrefixRules.ArithmeticPrefixRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup.
Import ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree.
Import ArithmeticJointReadbackData.ArithmeticJointReadbackData.

Import ArithmeticJointReadbackResources.ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.ArithmeticJointReadbackSyntax.
Import ArithmeticJointReadbackRanges.ArithmeticJointReadbackRanges.

Import ArithmeticJointReadbackUpdates.ArithmeticJointReadbackUpdates.

Import ArithmeticJointReadbackRaw.ArithmeticJointReadbackRaw.

Import ArithmeticJointReadbackExpansion.ArithmeticJointReadbackExpansion.

Import ArithmeticJointReadbackStructural.ArithmeticJointReadbackStructural.

Import ArithmeticJointReadbackBinderResources.ArithmeticJointReadbackBinderResources.
Import ArithmeticJointReadbackIdentitySyntax.ArithmeticJointReadbackIdentitySyntax.
Import ArithmeticJointReadbackBetaEnvironment.ArithmeticJointReadbackBetaEnvironment.
Import ArithmeticJointReadbackBetaPreparation.ArithmeticJointReadbackBetaPreparation.
Import ArithmeticJointReadbackBetaInputs.ArithmeticJointReadbackBetaInputs.
Definition with_raw G P h r n t b ct cb A B u du U v w l s q a e sa sb r0 wr I x
 (HM:derives G (conditions P)) (IH:derives G (before (ArithmeticJointReadbackSyntax.property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (application P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e))
 (HW:derives G (Le (Succ wr) w)) (BA:derives G (Le sa s)) (BB:derives G (Le sb s))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadN n t ct A sa))
 (RD:derives G (read P ArithmeticNormalizedProgram.ReadN (Succ n) b cb B sb))
 (ID:derives G (identity P n I))
 (BF:derives G (Le (binary GExtend I U) (source_bound P)))
 (WF:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r0;n;binary GExtend I U;B;v] wr))
 (PD:derives G (push_data P l a n I u U))
 (HD:derives G (raw_data P a (pushed_exponent P a e) (bound l wr sb) n (binary GExtend I u) b x)) : derives G (result P n (binary TApp (binary TLam t b) u) v (bound l w s)).
Proof.
 pose proof (application_resources G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as HC.
 pose proof (application_function G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as RF.
 pose proof (application_argument G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as RU.
 pose proof (application_source G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as FS.
 pose proof (application_argument_mass G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as BQ.
 pose proof (application_code G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as ET.
 pose proof (ArithmeticScopeViews.node_children G AppNode (syntax_bound P) (syntax_table P) n (binary TLam t b) u (original_model G P HM) (application_scope G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI)) as SC.
 pose proof (ArithmeticScopeViews.node_children G LamNode (syntax_bound P) (syntax_table P) n t b (original_model G P HM) (and_left _ _ _ SC)) as SL.
 pose proof (count_children G P AppNode a (binary TLam t b) u HM (application_count G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI)) as CC.
 pose proof (count_children G P LamNode a t b HM (and_left _ _ _ CC)) as CL.
 pose proof (and_left _ _ _ SL) as ST.
 pose proof (and_right _ _ _ SL) as SB.
 pose proof (and_right _ _ _ SC) as SU.
 pose proof (and_right _ _ _ CL) as CT.
 pose proof (and_right _ _ _ CC) as CU.
 assert (EU:derives G (ArithmeticPairEnvelope.envelope e u)) by (eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,second_bound|exact ET]).
 assert (EB:derives G (ArithmeticPairEnvelope.envelope e b)).
 { eapply ArithmeticRawExponentBudget.code_smaller;[|exact ET].
   eapply transitive;[apply forget_successor,second_bound|apply forget_successor,first_bound]. }
 assert (BU:derives G (Le U (source_bound P))) by
 (apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;binary TLam A B;U;v] 3 FS)).
 pose proof (pushed_envelope G P l w s a e n n I u HC ID EU) as EE.
 pose proof (recursive_inputs G P l w s a e n I u U r0 b cb B x v wr sb HM HC HW BB RD WF PD SB CT EE EB HD) as RI.
 pose proof (replacement_resources G P true r0 n (Succ n) (binary GExtend I u) (binary GExtend I U) b cb B x v wr l sb (Add a a) (beta_exponent P a e) RI) as CH.
 pose proof (replacement_output_scope G P true r0 n (Succ n) (binary GExtend I u) (binary GExtend I U) b cb B x v wr l sb (Add a a) (beta_exponent P a e) RI) as SX.
 pose proof (replacement_output_code G P true r0 n (Succ n) (binary GExtend I u) (binary GExtend I U) b cb B x v wr l sb (Add a a) (beta_exponent P a e) RI) as EX.
 pose proof (replacement_raw G P true r0 n (Succ n) (binary GExtend I u) (binary GExtend I U) b cb B x v wr l sb (Add a a) (beta_exponent P a e) RI) as RX.
 assert (HR:derives G (result P n x v (bound l wr sb))).
 { eapply prior_replacement;[exact IH| |exact RI].
   eapply transitive;[|exact HB]. apply ArithmeticReadbackRawReserve.edge.
   exact (ArithmeticReadbackRecursionFuel.work_child G l w wr s sb (common_log_floor G P l w s a e n n HC) HW BB (read_positive G P _ _ _ _ _ _ HM RD)). }
 assert (SS:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Substitute [Zero;u;b;x])).
 { eapply original_substitution;[exact HM|exact ID|exact SB|exact SU|exact RX| | |].
   - eapply transitive;[exact (target_context_bound G P l w s a e n n HC)|apply ArithmeticAdditionCancellation.extend_right].
   - exact (raw_bound G P l w s a e n n b HC EB).
   - exact (raw_bound G P l w s a e n n u HC EU). }
 eapply ArithmeticJointReadbackBetaResult.from_result;
 [exact HM|exact HC|exact (read_positive G P _ _ _ _ _ _ HM RF)|exact HW|exact BB|exact RT|exact RU|exact BA|exact BQ|exact ST|exact SB|exact SU|exact SX|exact SS|exact ET| | |exact HR].
 - exact (raw_bound G P l wr sb (Add a a) (beta_exponent P a e) n (Succ n) x CH EX).
 - eapply source_endpoint_bound;[exact HC|].
   apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;binary TLam A B;U;v] 4 FS).
Defined.
Definition from_components G P h r n t b ct cb A B u du U v w l s q a e sa sb r0 wr I
 (HM:derives G (conditions P)) (IH:derives G (before (ArithmeticJointReadbackSyntax.property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (application P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e))
 (HW:derives G (Le (Succ wr) w)) (BA:derives G (Le sa s)) (BB:derives G (Le sb s))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadN n t ct A sa))
 (RD:derives G (read P ArithmeticNormalizedProgram.ReadN (Succ n) b cb B sb))
 (ID:derives G (identity P n I))
 (BF:derives G (Le (binary GExtend I U) (source_bound P)))
 (WF:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r0;n;binary GExtend I U;B;v] wr)) : derives G (result P n (binary TApp (binary TLam t b) u) v (bound l w s)).
Proof.
 pose proof (application_resources G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as HC.
 pose proof (application_function G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as RF.
 pose proof (application_argument G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as RU.
 pose proof (application_source G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as FS.
 pose proof (application_argument_mass G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as BQ.
 pose proof (application_code G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI) as ET.
 pose proof (ArithmeticScopeViews.node_children G AppNode (syntax_bound P) (syntax_table P) n (binary TLam t b) u (original_model G P HM) (application_scope G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI)) as SC.
 pose proof (ArithmeticScopeViews.node_children G LamNode (syntax_bound P) (syntax_table P) n t b (original_model G P HM) (and_left _ _ _ SC)) as SL.
 pose proof (count_children G P AppNode a (binary TLam t b) u HM (application_count G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI)) as CC.
 pose proof (count_children G P LamNode a t b HM (and_left _ _ _ CC)) as CL.
 pose proof (and_left _ _ _ SL) as ST.
 pose proof (and_right _ _ _ SL) as SB.
 pose proof (and_right _ _ _ SC) as SU.
 pose proof (and_right _ _ _ CL) as CT.
 pose proof (and_right _ _ _ CC) as CU.
 assert (EU:derives G (ArithmeticPairEnvelope.envelope e u)) by (eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,second_bound|exact ET]).
 assert (EB:derives G (ArithmeticPairEnvelope.envelope e b)).
 { eapply ArithmeticRawExponentBudget.code_smaller;[|exact ET].
   eapply transitive;[apply forget_successor,second_bound|apply forget_successor,first_bound]. }
 assert (BU:derives G (Le U (source_bound P))) by
 (apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;binary TLam A B;U;v] 3 FS)).
 pose proof (prepare G P l w s a e n I u du U q b wr sb HM HC HW BB (read_positive G P _ _ _ _ _ _ HM RD) ID RU BQ SU CU SB CT EU EB BU BF) as PRE.
 pose proof (and_left _ _ _ PRE) as PD.
 pose proof (and_right _ _ _ PRE) as RC.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM;try cbn [map rename_term] in PHM;try rewrite !binary_rename in PHM.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite before_rename,ArithmeticJointReadbackSyntax.property_rename in PIH;try rewrite !binary_rename in PIH;try rewrite !bound_rename in PIH;try cbn [map rename_term] in PIH;try rewrite !binary_rename in PIH.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula] in PHB;try rewrite !binary_rename in PHB;try rewrite !bound_rename in PHB;try cbn [map rename_term] in PHB;try rewrite !binary_rename in PHB.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite application_rename in PHI;try rewrite !binary_rename in PHI;try rewrite !bound_rename in PHI;try cbn [map rename_term] in PHI;try rewrite !binary_rename in PHI.
 pose proof (renaming _ _ Datatypes.S HW) as PHW;cbn [rename_formula] in PHW;try rewrite !binary_rename in PHW;try rewrite !bound_rename in PHW;try cbn [map rename_term] in PHW;try rewrite !binary_rename in PHW.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;try rewrite !binary_rename in PBA;try rewrite !bound_rename in PBA;try cbn [map rename_term] in PBA;try rewrite !binary_rename in PBA.
 pose proof (renaming _ _ Datatypes.S BB) as PBB;cbn [rename_formula] in PBB;try rewrite !binary_rename in PBB;try rewrite !bound_rename in PBB;try cbn [map rename_term] in PBB;try rewrite !binary_rename in PBB.
 pose proof (renaming _ _ Datatypes.S RT) as PRT;rewrite read_rename in PRT;try rewrite !binary_rename in PRT;try rewrite !bound_rename in PRT;try cbn [map rename_term] in PRT;try rewrite !binary_rename in PRT.
 pose proof (renaming _ _ Datatypes.S RD) as PRD;rewrite read_rename in PRD;try rewrite !binary_rename in PRD;try rewrite !bound_rename in PRD;try cbn [map rename_term] in PRD;try rewrite !binary_rename in PRD.
 pose proof (renaming _ _ Datatypes.S ID) as PID;rewrite identity_rename in PID;try rewrite !binary_rename in PID;try rewrite !bound_rename in PID;try cbn [map rename_term] in PID;try rewrite !binary_rename in PID.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;try rewrite !binary_rename in PBF;try rewrite !bound_rename in PBF;try cbn [map rename_term] in PBF;try rewrite !binary_rename in PBF.
 pose proof (renaming _ _ Datatypes.S WF) as PWF;rewrite worked_rename in PWF;try rewrite !binary_rename in PWF;try rewrite !bound_rename in PWF;try cbn [map rename_term] in PWF;try rewrite !binary_rename in PWF.
 pose proof (renaming _ _ Datatypes.S PD) as PPD;rewrite push_data_rename in PPD;try rewrite !binary_rename in PPD;try rewrite !bound_rename in PPD;try cbn [map rename_term] in PPD;try rewrite !binary_rename in PPD.
 unfold raw_certificate in RC.
 eapply ex_elim;[exact RC|];unfold shift_formula;rewrite result_rename,!binary_rename,bound_rename.
 eapply with_raw;[relax PHM|relax PIH|relax PHB|relax PHI|relax PHW|relax PBA|relax PBB|relax PRT|relax PRD|relax PID|relax PBF|relax PWF|relax PPD|].
 eapply and_right;apply here.
Defined.
End ArithmeticJointReadbackBetaCore.
Print Assumptions ArithmeticJointReadbackBetaCore.from_components.
