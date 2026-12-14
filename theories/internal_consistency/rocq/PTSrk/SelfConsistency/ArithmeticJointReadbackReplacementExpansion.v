(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackExpansion.
Module ArithmeticJointReadbackReplacementExpansion.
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

Definition mass_tail G z p q s (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p q) s)) :
 derives G (Le (Succ q) s).
Proof. eapply transitive;[|exact HS].
 eapply transitive;[apply successor_monotone,ArithmeticDigitBounds.extend_left|apply ArithmeticReadbackMassConstructors.join_right]. Defined.
Definition edge_twice G P l w s a e n k q (HC:derives G (common P l w s a e n k))
 (HQ:derives G (Le (Succ q) s)) : derives G (Le (Succ (Succ (bound l w q))) (bound l w s)).
Proof. apply two_edges,ArithmeticReadbackRecursionFuel.mass_child;
 [exact (common_log_floor G P l w s a e n k HC)|apply reflexive|exact HQ]. Defined.
Definition weak_prepare G P r n k E F t d c N x v w l s a e u q
 (HM:derives G (conditions P))
 (HI:derives G (replacement P true r n k E F t (binary CConversion d c) N x v w l s a e))
 (HQ:derives G (Le (Succ q) s))
 (HW:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [k;t;d;u])) :
 derives G (updated P a e (Succ (bound l w q)) u).
Proof.
 pose proof (replacement_resources G P true r n k E F t (binary CConversion d c) N x v w l s a e HI) as HC.
 eapply weak_update;[exact HM|exact HC|exact (input_context_bound G P l w s a e n k HC)|
 exact (replacement_input_count G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)|exact (replacement_input_scope G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)|exact HW|exact (edge_twice G P l w s a e n k q HC HQ)|exact (replacement_input_code G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)].
Defined.

Definition raw_prepare G P r n k E F t d c N x v w l s a e u q
 (HM:derives G (conditions P))
 (HI:derives G (replacement P true r n k E F t (binary CConversion d c) N x v w l s a e))
 (HQ:derives G (Le (Succ q) s))
 (HW:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [k;t;d;u]))
 (HU:derives G (updated P a e (Succ (bound l w q)) u)) :
 derives G (raw_certificate P (twice a) (weak_exponent P a e) (bound l w q) n E u).
Proof.
 pose proof (replacement_resources G P true r n k E F t (binary CConversion d c) N x v w l s a e HI) as HC.
 pose proof (replacement_raw_scope G P true r n k E F t (binary CConversion d c) N x v w l s a e HI) as SE.
 assert (HD:derives G (Le (Succ (bound l w q)) (bound l w s))) by
 (apply forget_successor;exact (edge_twice G P l w s a e n k q HC HQ)).
 eapply raw_update.
 - exact HM.
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.left_monotone;exact HD|exact (common_target_context G P l w s a e n k HC)].
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.left_monotone;exact HD|exact (common_input_context G P l w s a e n k HC)].
 - exact (and_left _ _ _ HU).
 - exact (and_left _ _ _ (and_right _ _ _ HU)).
 - apply reflexive.
 - exact SE.
 - exact (updated_scope G P a e (Succ (bound l w q)) k t d u HM (input_context_bound G P l w s a e n k HC) HW HU).
 - eapply list_enlarge;[exact HM|apply ArithmeticExponentLaws.monotone,ArithmeticAdditionCancellation.extend_right| | |exact (replacement_raw_list G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)].
   + apply ArithmeticExponentLaws.monotone;exact (ArithmeticReadbackRawReserve.current G (Succ Zero) (twice a) (Succ (bound l w q)) (count_log P) (and_left _ _ _ HU)).
   + apply reflects;exact (field_bound G (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 2 SE).
 - exact (updated_count G P a e (Succ (bound l w q)) u HU).
 - eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|exact (replacement_environment_code G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)].
 - exact (updated_envelope G P a e (Succ (bound l w q)) u HU).
Defined.

Definition child_inputs G P r n k E F t d c N x v w l s a e u q y
 (HM:derives G (conditions P))
 (HI:derives G (replacement P true r n k E F t (binary CConversion d c) N x v w l s a e))
 (HQ:derives G (Le (Succ q) s))
 (HW:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [k;t;d;u]))
 (HR:derives G (read P ArithmeticNormalizedProgram.ReadN k u c N q))
 (HU:derives G (updated P a e (Succ (bound l w q)) u))
 (HD:derives G (raw_data P (twice a) (weak_exponent P a e) (bound l w q) n E u y)) :
 derives G (replacement P true r n k E F u c N y v w l q (count_after a) (code_after P a e)).
Proof.
 pose proof (replacement_resources G P true r n k E F t (binary CConversion d c) N x v w l s a e HI) as HC.
 assert (AC:derives G (Le a (count_after a))) by (eapply transitive;apply ArithmeticAdditionCancellation.extend_right).
 assert (EC:derives G (Le e (code_after P a e))) by (eapply transitive;apply ArithmeticReplacementCodeBudget.input_lower).
 assert (CG:derives G (Le (Exp (count_after a)) (nodes P))) by
 (apply ArithmeticExponentLaws.monotone;exact (ArithmeticReadbackRawReserve.current G (Succ Zero) (count_after a) (bound l w q) (count_log P) (and_left _ _ _ HD))).
 pose proof (and_right _ _ _ (and_right _ _ _ HD)) as D0.
 pose proof (and_left _ _ _ D0) as RY.
 pose proof (and_right _ _ _ D0) as D1.
 pose proof (and_left _ _ _ D1) as SY.
 pose proof (and_right _ _ _ D1) as D2.
 pose proof (and_left _ _ _ D2) as CY;pose proof (and_right _ _ _ D2) as EY.
 unfold replacement;apply and_intro.
 - eapply common_rebudget;[exact HC|apply forget_successor;exact HQ|exact AC|exact EC|exact (and_left _ _ _ HD)|exact (and_left _ _ _ (and_right _ _ _ HD))].
 - apply and_intro;[exact HR|].
   apply and_intro;[exact (replacement_source G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)|].
   apply and_intro;[exact (replacement_work G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)|].
   apply and_intro;[exact (replacement_environment G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)|].
   apply and_intro;[exact (replacement_raw_scope G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)|].
   apply and_intro;[exact (replacement_normal_scope G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)|].
   apply and_intro;[exact RY|].
   apply and_intro;[exact (updated_scope G P a e (Succ (bound l w q)) k t d u HM (input_context_bound G P l w s a e n k HC) HW HU)|].
   apply and_intro;[exact SY|].
   apply and_intro;[eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticExponentLaws.monotone,ArithmeticAdditionCancellation.extend_right|exact (updated_count G P a e (Succ (bound l w q)) u HU)]|].
   apply and_intro;[exact CY|].
   apply and_intro.
   + eapply list_enlarge;[exact HM|apply ArithmeticExponentLaws.monotone;exact AC|exact CG| |exact (replacement_raw_list G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)].
     apply reflects;exact (field_bound G (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 2 (replacement_raw_scope G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)).
   + apply and_intro.
     * eapply list_enlarge;[exact HM|apply ArithmeticExponentLaws.monotone;exact AC|exact CG| |exact (replacement_normal_list G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)].
       apply reflects;exact (field_bound G (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;F] 2 (replacement_normal_scope G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)).
     * apply and_intro;[eapply ArithmeticCallEnvelope.enlarge;[exact EC|exact (replacement_environment_code G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)]|].
       apply and_intro;[eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|exact (updated_envelope G P a e (Succ (bound l w q)) u HU)]|].
       apply and_intro;[exact EY|apply eq_reflexivity].
Defined.

Definition with_raw G P b r n k E F t d c N x v w l s a e u q y z p
 (HM:derives G (conditions P)) (IH:derives G (before (property P) b))
 (HB:derives G (Le (bound l w s) b))
 (HI:derives G (replacement P true r n k E F t (binary CConversion d c) N x v w l s a e))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p q) s))
 (HZ:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P) (atom CConversion) z))
 (HW:derives G (read P ArithmeticNormalizedProgram.WeakTarget k t d u p))
 (HR:derives G (read P ArithmeticNormalizedProgram.ReadN k u c N q))
 (HU:derives G (updated P a e (Succ (bound l w q)) u))
 (HD:derives G (raw_data P (twice a) (weak_exponent P a e) (bound l w q) n E u y)) :
 derives G (result P n x v (bound l w s)).
Proof.
 pose proof (replacement_resources G P true r n k E F t (binary CConversion d c) N x v w l s a e HI) as HC.
 pose proof (mass_tail G z p q s HS) as HQ.
 pose proof (child_inputs G P r n k E F t d c N x v w l s a e u q y HM HI HQ (and_right _ _ _ HW) HR HU HD) as CH.
 assert (RS:derives G (result P n y v (bound l w q))).
 { eapply prior_replacement;[exact IH| |exact CH].
   eapply transitive;[apply forget_successor;exact (edge_twice G P l w s a e n k q HC HQ)|exact HB]. }
 assert (BN:derives G (Le n (endpoint P))) by
 (eapply transitive;[exact (target_context_bound G P l w s a e n k HC)|apply ArithmeticAdditionCancellation.extend_right]).
 pose proof (raw_bound G P l w s a e n k x HC (replacement_output_code G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)) as BX.
 assert (BV:derives G (Le v (endpoint P))).
 { eapply source_endpoint_bound;[exact HC|].
   apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;F;N;v] 4 (replacement_source G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)). }
 eapply expand_result;[exact HM|exact HC|exact HZ| |exact HS|exact RS|exact BN|exact BX|exact BV].
 eapply weak_transport;[exact HM|exact (replacement_raw_scope G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)|exact HW|exact (replacement_raw G P true r n k E F t (binary CConversion d c) N x v w l s a e HI)| |exact BN|exact BX| |].
 - exact (replacement_raw G P true r n k E F u c N y v w l q (count_after a) (code_after P a e) CH).
 - exact (raw_bound G P l w q (count_after a) (code_after P a e) n k y
   (replacement_resources G P true r n k E F u c N y v w l q (count_after a) (code_after P a e) CH)
   (replacement_output_code G P true r n k E F u c N y v w l q (count_after a) (code_after P a e) CH)).
 - eapply transitive;[|exact (output_mass G P l w s a e n k HC)].
   eapply transitive;[|apply input_bound].
   eapply transitive;[|exact HS].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|apply ArithmeticReadbackMassConstructors.join_right].
Defined.

Definition from_masses G P b r n k E F t d c N x v w l s a e u q z p
 (HM:derives G (conditions P)) (IH:derives G (before (property P) b))
 (HB:derives G (Le (bound l w s) b))
 (HI:derives G (replacement P true r n k E F t (binary CConversion d c) N x v w l s a e))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p q) s))
 (HZ:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P) (atom CConversion) z))
 (HW:derives G (read P ArithmeticNormalizedProgram.WeakTarget k t d u p))
 (HR:derives G (read P ArithmeticNormalizedProgram.ReadN k u c N q)) :
 derives G (result P n x v (bound l w s)).
Proof.
 pose proof (mass_tail G z p q s HS) as HQ.
 pose proof (weak_prepare G P r n k E F t d c N x v w l s a e u q HM HI HQ (and_right _ _ _ HW)) as HU.
 pose proof (raw_prepare G P r n k E F t d c N x v w l s a e u q HM HI HQ (and_right _ _ _ HW) HU) as HRAW.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;try rewrite binary_rename in PHM;try rewrite bound_rename in PHM.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite before_rename,property_rename in PIH;cbn [map rename_term] in PIH;try rewrite binary_rename in PIH;try rewrite bound_rename in PIH.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula] in PHB;cbn [map rename_term] in PHB;try rewrite binary_rename in PHB;try rewrite bound_rename in PHB.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite replacement_rename in PHI;cbn [map rename_term] in PHI;try rewrite binary_rename in PHI;try rewrite bound_rename in PHI.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;cbn [rename_formula] in PHS;cbn [map rename_term] in PHS;try rewrite binary_rename in PHS;try rewrite bound_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;rewrite ArithmeticCertificateMassProgram.fact_rename,carrier_rename in PHZ;cbn [map rename_term] in PHZ;try rewrite binary_rename in PHZ;try rewrite bound_rename in PHZ.
 pose proof (renaming _ _ Datatypes.S HW) as PHW;rewrite read_rename in PHW;cbn [map rename_term] in PHW;try rewrite binary_rename in PHW;try rewrite bound_rename in PHW.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite read_rename in PHR;cbn [map rename_term] in PHR;try rewrite binary_rename in PHR;try rewrite bound_rename in PHR.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;rewrite updated_rename in PHU;cbn [map rename_term] in PHU;try rewrite binary_rename in PHU;try rewrite bound_rename in PHU.

 eapply ex_elim;[exact HRAW|];unfold shift_formula;rewrite result_rename,bound_rename.
 eapply with_raw;[relax PHM|relax PIH|relax PHB|relax PHI|relax PHS|relax PHZ|relax PHW|relax PHR|relax PHU|eapply and_right;apply here].
Defined.
Definition from_view G P b r n k E F t d c N x v w l s a e u
 (HM:derives G (conditions P)) (IH:derives G (before (property P) b))
 (HB:derives G (Le (bound l w s) b))
 (HI:derives G (replacement P true r n k E F t (binary CConversion d c) N x v w l s a e))
 (HW:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [k;t;d;u]))
 (HR:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [k;u;c;N])) :
 derives G (result P n x v (bound l w s)).
Proof.
 pose proof (replacement_read G P true r n k E F t (binary CConversion d c) N x v w l s a e HI) as RR.
 pose proof (ArithmeticCertificateMassBinaryView.binary_view G (carrier (mass_resource P)) (mass_table P)
 CConversion d c s (mass_model G P HM) (and_left _ _ _ RR)) as MV.
 pose proof (push 3 (carrier (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;try rewrite binary_rename in PHM;try rewrite bound_rename in PHM.
 pose proof (push 3 (carrier (mass_resource P)) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH;cbn [map rename_term] in PIH;try rewrite binary_rename in PIH;try rewrite bound_rename in PIH.
 pose proof (push 3 (carrier (mass_resource P)) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;cbn [map rename_term] in PHB;try rewrite binary_rename in PHB;try rewrite bound_rename in PHB.
 pose proof (push 3 (carrier (mass_resource P)) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI;cbn [map rename_term] in PHI;try rewrite binary_rename in PHI;try rewrite bound_rename in PHI.
 pose proof (push 3 (carrier (mass_resource P)) G _ HW) as PHW;unfold ArithmeticQuantifierBlocks.raise in PHW;rewrite ArithmeticNormalizedFacts.fact_rename in PHW;cbn [map rename_term] in PHW;try rewrite binary_rename in PHW;try rewrite bound_rename in PHW.
 pose proof (push 3 (carrier (mass_resource P)) G _ HR) as PHR;unfold ArithmeticQuantifierBlocks.raise in PHR;rewrite ArithmeticNormalizedFacts.fact_rename in PHR;cbn [map rename_term] in PHR;try rewrite binary_rename in PHR;try rewrite bound_rename in PHR.

 unfold ArithmeticCertificateMassBinaryView.view in MV;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact MV].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 eapply from_masses;[relax PHM|relax PIH|relax PHB|relax PHI| | | |].
 - eapply and_left;apply here.
 - eapply and_left;eapply and_right;apply here.
 - apply and_intro;[eapply and_left;eapply and_right;eapply and_right;apply here|relax PHW].
 - apply and_intro;[eapply and_right;eapply and_right;eapply and_right;apply here|relax PHR].
Defined.
Definition replacement_expand G P b r n k E F t d c N x v w l s a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) b))
 (HB:derives G (Le (bound l w s) b))
 (HI:derives G (replacement P true r n k E F t (binary CConversion d c) N x v w l s a e)) :
 derives G (result P n x v (bound l w s)).
Proof.
 pose proof (expand_readback G P k t d c N HM (and_right _ _ _ (replacement_read G P true r n k E F t (binary CConversion d c) N x v w l s a e HI))) as RV.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;try rewrite binary_rename in PHM;try rewrite bound_rename in PHM.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite before_rename,property_rename in PIH;cbn [map rename_term] in PIH;try rewrite binary_rename in PIH;try rewrite bound_rename in PIH.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula] in PHB;cbn [map rename_term] in PHB;try rewrite binary_rename in PHB;try rewrite bound_rename in PHB.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite replacement_rename in PHI;cbn [map rename_term] in PHI;try rewrite binary_rename in PHI;try rewrite bound_rename in PHI.

 eapply ex_elim;[exact RV|];unfold shift_formula;rewrite result_rename,bound_rename.
 eapply from_view;[relax PHM|relax PIH|relax PHB|relax PHI| |].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticJointReadbackReplacementExpansion.
Print Assumptions ArithmeticJointReadbackReplacementExpansion.with_raw.
Print Assumptions ArithmeticJointReadbackReplacementExpansion.replacement_expand.
