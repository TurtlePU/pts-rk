(** Application replacement from the parent inputs alone. All actual
    child operations, readbacks and masses are extracted from literal views. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackNodeCases.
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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBinderResources ArithmeticJointReadbackBinderSupport ArithmeticJointReadbackBinderAssembly ArithmeticWorkerWorkSource ArithmeticWorkerWorkBounds ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBinderInputs.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackCallback ArithmeticJointReadbackApplicationInputs.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackReplacementApplication ArithmeticJointReadbackApplicationView ArithmeticJointReadbackEquality ArithmeticRawReplacementNodeView.
Module ArithmeticJointReadbackApplicationCase.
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
Import ArithmeticJointReadbackBinderAssembly.ArithmeticJointReadbackBinderAssembly.
Import ArithmeticJointReadbackBinderInputs.ArithmeticJointReadbackBinderInputs.
Import ArithmeticJointReadbackReplacementApplication.ArithmeticJointReadbackReplacementApplication ArithmeticJointReadbackApplicationView.ArithmeticJointReadbackApplicationView ArithmeticJointReadbackEquality.ArithmeticJointReadbackEquality.
Definition with_raw G P h r n k E F t u c d N U outx outv w l s a e mu p q vi vj wi wj wk rx ry D
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) outx outv w l s a e))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass mu p q) s))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadA k t c N p))
 (RU:derives G (read P ArithmeticNormalizedProgram.ReadN k u d U q))
 (WV:derives G (work_value P r n F N U outv w vi vj wi wj wk))
 (RV:derives G (ArithmeticRawReplacementNodeView.point AppNode (raw_table P) (Succ (map_bound P)) n E t u outx rx ry D)) : derives G (result P n outx outv (bound l w s)).
Proof.
 pose proof (and_left _ _ _ RV) as EX.
 pose proof (and_left _ _ _ WV) as EW.
 pose proof (replacement_x_equal G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) outx outv w l s a e (binary TApp rx ry) EX HI) as H1.
 eapply ArithmeticReadbackSupportSyntax.certificate_t_equal;[apply symmetry;exact EX|].
 eapply from_components;[exact HM|exact IH|exact HB|exact H1| |exact HS|exact RT|exact RU| | | | |].
 - eapply right_equality;[exact EW|apply reflexive].
 - exact (and_left _ _ _ (and_right _ _ _ WV)).
 - exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ WV))).
 - exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ WV))).
 - exact (and_left _ _ _ (and_right _ _ _ RV)).
 - exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ RV))).
Defined.
Definition with_source G P h r n k E F t u c d N U outx outv w l s a e mu p q vi vj wi wj wk
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) outx outv w l s a e))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass mu p q) s))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadA k t c N p))
 (RU:derives G (read P ArithmeticNormalizedProgram.ReadN k u d U q))
 (WV:derives G (work_value P r n F N U outv w vi vj wi wj wk)) : derives G (result P n outx outv (bound l w s)).
Proof.
 pose proof (ArithmeticRawReplacementNodeView.node_view G AppNode (map_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P)
 n E t u outx (raw_model G P HM) (replacement_raw G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) outx outv w l s a e HI)) as RV.
 pose proof (push 3 (map_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM.
 pose proof (push 3 (map_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH;try rewrite !binary_rename in PIH;try rewrite !bound_rename in PIH.
 pose proof (push 3 (map_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;try rewrite !binary_rename in PHB;try rewrite !bound_rename in PHB.
 pose proof (push 3 (map_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI;try rewrite !binary_rename in PHI;try rewrite !bound_rename in PHI.
 pose proof (push 3 (map_bound P) G _ HS) as PHS;unfold ArithmeticQuantifierBlocks.raise in PHS;cbn [rename_formula rename_term] in PHS;try rewrite !binary_rename in PHS;try rewrite !bound_rename in PHS.
 pose proof (push 3 (map_bound P) G _ RT) as PRT;unfold ArithmeticQuantifierBlocks.raise in PRT;rewrite read_rename in PRT;try rewrite !binary_rename in PRT;try rewrite !bound_rename in PRT.
 pose proof (push 3 (map_bound P) G _ RU) as PRU;unfold ArithmeticQuantifierBlocks.raise in PRU;rewrite read_rename in PRU;try rewrite !binary_rename in PRU;try rewrite !bound_rename in PRU.
 pose proof (push 3 (map_bound P) G _ WV) as PWV;unfold ArithmeticQuantifierBlocks.raise in PWV;rewrite work_value_rename in PWV;try rewrite !binary_rename in PWV;try rewrite !bound_rename in PWV.
 unfold ArithmeticRawReplacementNodeView.result in RV;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact RV].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 eapply with_raw;[relax PHM|relax PIH|relax PHB|relax PHI|relax PHS|relax PRT|relax PRU|relax PWV|apply here].
Defined.
Definition from_masses G P h r n k E F t u c d N U outx outv w l s a e mu p q
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) outx outv w l s a e))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass mu p q) s))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadA k t c N p))
 (RU:derives G (read P ArithmeticNormalizedProgram.ReadN k u d U q)) : derives G (result P n outx outv (bound l w s)).
Proof.
 pose proof (application_work G P r n F N U outv w HM (replacement_work G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) outx outv w l s a e HI)) as WV.
 pose proof (push 5 (work_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM.
 pose proof (push 5 (work_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH;try rewrite !binary_rename in PIH;try rewrite !bound_rename in PIH.
 pose proof (push 5 (work_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;try rewrite !binary_rename in PHB;try rewrite !bound_rename in PHB.
 pose proof (push 5 (work_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI;try rewrite !binary_rename in PHI;try rewrite !bound_rename in PHI.
 pose proof (push 5 (work_bound P) G _ HS) as PHS;unfold ArithmeticQuantifierBlocks.raise in PHS;cbn [rename_formula rename_term] in PHS;try rewrite !binary_rename in PHS;try rewrite !bound_rename in PHS.
 pose proof (push 5 (work_bound P) G _ RT) as PRT;unfold ArithmeticQuantifierBlocks.raise in PRT;rewrite read_rename in PRT;try rewrite !binary_rename in PRT;try rewrite !bound_rename in PRT.
 pose proof (push 5 (work_bound P) G _ RU) as PRU;unfold ArithmeticQuantifierBlocks.raise in PRU;rewrite read_rename in PRU;try rewrite !binary_rename in PRU;try rewrite !bound_rename in PRU.
 unfold work_view in WV;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact WV].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 eapply with_source;[relax PHM|relax PIH|relax PHB|relax PHI|relax PHS|relax PRT|relax PRU|apply here].
Defined.
Definition from_reads G P h r n k E F t u c d N U outx outv w l s a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) outx outv w l s a e))
 (RT:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadA [k;t;c;N]))
 (RU:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [k;u;d;U])) : derives G (result P n outx outv (bound l w s)).
Proof.
 pose proof (ArithmeticCertificateMassBinaryView.binary_view G (carrier (mass_resource P)) (mass_table P)
 TApp c d s (mass_model G P HM) (and_left _ _ _ (replacement_read G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) outx outv w l s a e HI))) as MV.
 pose proof (push 3 (carrier (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM.
 pose proof (push 3 (carrier (mass_resource P)) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH;try rewrite !binary_rename in PIH;try rewrite !bound_rename in PIH.
 pose proof (push 3 (carrier (mass_resource P)) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;try rewrite !binary_rename in PHB;try rewrite !bound_rename in PHB.
 pose proof (push 3 (carrier (mass_resource P)) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI;try rewrite !binary_rename in PHI;try rewrite !bound_rename in PHI.
 pose proof (push 3 (carrier (mass_resource P)) G _ RT) as PRT;unfold ArithmeticQuantifierBlocks.raise in PRT;rewrite ArithmeticNormalizedFacts.fact_rename in PRT;try rewrite !binary_rename in PRT;try rewrite !bound_rename in PRT.
 pose proof (push 3 (carrier (mass_resource P)) G _ RU) as PRU;unfold ArithmeticQuantifierBlocks.raise in PRU;rewrite ArithmeticNormalizedFacts.fact_rename in PRU;try rewrite !binary_rename in PRU;try rewrite !bound_rename in PRU.
 unfold ArithmeticCertificateMassBinaryView.view in MV;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact MV].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 eapply from_masses;[relax PHM|relax PIH|relax PHB|relax PHI| | |].
 - eapply and_left;apply here.
 - apply and_intro;[eapply and_left;eapply and_right;eapply and_right;apply here|relax PRT].
 - apply and_intro;[eapply and_right;eapply and_right;eapply and_right;apply here|relax PRU].
Defined.
Definition replacement_application G P h r n k E F t u c d N U outx outv w l s a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) outx outv w l s a e)) : derives G (result P n outx outv (bound l w s)).
Proof.
 pose proof (application_read G P k t u c d N U HM (and_right _ _ _ (replacement_read G P false r n k E F (binary TApp t u) (binary TApp c d) (binary TApp N U) outx outv w l s a e HI))) as RV.
 eapply from_reads;[exact HM|exact IH|exact HB|exact HI|exact (and_left _ _ _ RV)|exact (and_right _ _ _ RV)].
Defined.
End ArithmeticJointReadbackApplicationCase.
Print Assumptions ArithmeticJointReadbackApplicationCase.replacement_application.
