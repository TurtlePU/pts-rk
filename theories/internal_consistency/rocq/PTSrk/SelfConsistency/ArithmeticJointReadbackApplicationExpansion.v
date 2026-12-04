(** Application expansion in the joint bounded readback induction.
    Hidden reducts, component masses and the output certificate are constructed
    from the literal input facts and the strict smaller induction hypothesis. *)
From Stdlib Require Import Lists.List Lia.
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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackApplicationPreparation.
Module ArithmeticJointReadbackApplicationExpansion.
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

Definition function_values G P l w s a e n f d g u v z p b c o
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n n))
 (HZ:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P) (atom CConversion) z))
 (HW:derives G (read P ArithmeticNormalizedProgram.WeakTarget n f d g p))
 (HP:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p b) s))
 (HO:derives G (Le o (bound l w b)))
 (HR:derives G (read P ArithmeticNormalizedProgram.ReadN n (binary TApp g u) c v o))
 (SU:derives G (scope P n u))
 (BN:derives G (Le n (endpoint P))) (BF:derives G (Le (binary TApp f u) (endpoint P)))
 (BG:derives G (Le (binary TApp g u) (endpoint P))) (BV:derives G (Le v (endpoint P))) :
 derives G (result P n (binary TApp f u) v (bound l w s)).
Proof.
 assert (HB:derives G (Le (ArithmeticReadbackMassLinear.function_mass p o) (bound l w s))).
 { eapply transitive;[eapply ArithmeticReadbackMassLinear.function_bound|apply bound_monotone;[apply reflexive|apply reflexive|exact HP]].
   - exact (common_log_floor G P l w s a e n n HC).
   - exact (ArithmeticCertificateMassPositive.positive G (carrier (mass_resource P)) (mass_table P) (atom CConversion) z (mass_model G P HM) HZ).
   - exact (read_positive G P ArithmeticNormalizedProgram.WeakTarget n f d g p HM HW).
   - exact HO. }
 assert (BM:derives G (Le (ArithmeticReadbackMassLinear.function_mass p o) (mass_limit (mass_resource P)))) by
 (eapply transitive;[exact HB|exact (output_mass G P l w s a e n n HC)]).
 assert (BW:derives G (Le (ArithmeticReadbackMassConstructors.unary_mass (Succ (atom SAppLeft)) p) (mass_limit (mass_resource P)))).
 { eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_right|exact BM]. }
 assert (ZF:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P) (atom SAppLeft) (Succ (atom SAppLeft)))).
 { apply ArithmeticReadbackMassConstructors.tag_fact;[exact (mass_model G P HM)|].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact BW]. }
 assert (ZC:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P) (atom CConversion) (Succ (atom CConversion)))).
 { apply ArithmeticReadbackMassConstructors.tag_fact;[exact (mass_model G P HM)|].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact BM]. }
 pose proof (ArithmeticReadbackSupportAssembly.function G (mass_resource P) (endpoint P) (mass_table P)
 (syntax_table P) (Succ (syntax_bound P)) (normal_bound P) (normal_table P) n f u d g (Succ (atom SAppLeft)) p
 (mass_model G P HM) (normal_model G P HM) (assembly_capacity G P HM) ZF HW SU BW BN BF BG) as WF.
 eapply result_from_read;[exact HM|exact HC|exact HB|].
 eapply ArithmeticReadbackSupportAssembly.expand;
 [exact (mass_model G P HM)|exact (normal_model G P HM)|exact (assembly_capacity G P HM)|exact ZC|exact WF|exact HR|exact BM|exact BN|exact BF|exact BV].
Defined.
Definition function_result G P l w s a e n f d g u v z p b
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n n))
 (HZ:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P) (atom CConversion) z))
 (HW:derives G (read P ArithmeticNormalizedProgram.WeakTarget n f d g p))
 (HP:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p b) s))
 (HR:derives G (result P n (binary TApp g u) v (bound l w b)))
 (SU:derives G (scope P n u))
 (BN:derives G (Le n (endpoint P))) (BF:derives G (Le (binary TApp f u) (endpoint P)))
 (BG:derives G (Le (binary TApp g u) (endpoint P))) (BV:derives G (Le v (endpoint P))) :
 derives G (result P n (binary TApp f u) v (bound l w s)).
Proof.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HC) as PHC;unfold ArithmeticQuantifierBlocks.raise in PHC;rewrite common_rename in PHC.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HZ) as PHZ;unfold ArithmeticQuantifierBlocks.raise in PHZ;rewrite ArithmeticCertificateMassProgram.fact_rename,carrier_rename in PHZ.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HW) as PHW;unfold ArithmeticQuantifierBlocks.raise in PHW;rewrite read_rename in PHW.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HP) as PHP;unfold ArithmeticQuantifierBlocks.raise in PHP;cbn [rename_formula] in PHP.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ SU) as PSU;unfold ArithmeticQuantifierBlocks.raise in PSU;rewrite scope_rename in PSU.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BN) as PBN;unfold ArithmeticQuantifierBlocks.raise in PBN;cbn [rename_formula] in PBN.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BF) as PBF;unfold ArithmeticQuantifierBlocks.raise in PBF;cbn [rename_formula] in PBF;rewrite binary_rename in PBF.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BG) as PBG;unfold ArithmeticQuantifierBlocks.raise in PBG;cbn [rename_formula] in PBG;rewrite binary_rename in PBG.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BV) as PBV;unfold ArithmeticQuantifierBlocks.raise in PBV;cbn [rename_formula] in PBV.
 unfold result,ArithmeticReadbackSupportSyntax.certificate in HR;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename,binary_rename.
 eapply function_values;
 [relax PHM|relax PHC|relax PHZ|relax PHW|relax PHP|eapply and_left;apply here|eapply and_right;apply here|relax PSU|relax PBN|relax PBF|relax PBG|relax PBV].
Defined.
Definition from_masses G P h r n f d c F u j U v w l s q a e g b z p
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h))
 (HI:derives G (application P r n f (binary CConversion d c) F u j U v w l s q a e))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p b) s))
 (HZ:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P) (atom CConversion) z))
 (HW:derives G (read P ArithmeticNormalizedProgram.WeakTarget n f d g p))
 (HR:derives G (read P ArithmeticNormalizedProgram.ReadN n g c F b)) :
 derives G (result P n (binary TApp f u) v (bound l w s)).
Proof.
 pose proof (application_resources G P r n f (binary CConversion d c) F u j U v w l s q a e HI) as HC.
 pose proof (ArithmeticJointReadbackReplacementExpansion.mass_tail G z p b s HS) as HQ.
 pose proof (ArithmeticJointReadbackApplicationPreparation.weak_prepare G P r n f d c F u j U v w l s q a e g b HM HI HQ (and_right _ _ _ HW)) as HU.
 pose proof (ArithmeticJointReadbackApplicationPreparation.node_prepare G P r n f d c F u j U v w l s q a e g b HM HI (and_right _ _ _ HW) HU) as HP.
 pose proof (ArithmeticJointReadbackApplicationPreparation.child_inputs G P r n f d c F u j U v w l s q a e g b HI HQ HR HP) as CH.
 assert (RS:derives G (result P n (binary TApp g u) v (bound l w b))).
 { eapply prior_application;[exact IH| |exact CH].
   eapply transitive;[apply forget_successor;exact (ArithmeticJointReadbackReplacementExpansion.edge_twice G P l w s a e n n b HC HQ)|exact HB]. }
 assert (BN:derives G (Le n (endpoint P))) by
 (eapply transitive;[exact (target_context_bound G P l w s a e n n HC)|apply ArithmeticAdditionCancellation.extend_right]).
 pose proof (raw_bound G P l w s a e n n (binary TApp f u) HC (application_code G P r n f (binary CConversion d c) F u j U v w l s q a e HI)) as BF.
 assert (BG:derives G (Le (binary TApp g u) (endpoint P))).
 { eapply transitive;[exact (ArithmeticJointReadbackApplicationPreparation.prepared_code G P a e (bound l w b) n g u HP)|apply ArithmeticDigitBounds.extend_left]. }
 assert (BV:derives G (Le v (endpoint P))).
 { eapply source_endpoint_bound;[exact HC|].
   apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;F;U;v] 4 (application_source G P r n f (binary CConversion d c) F u j U v w l s q a e HI)). }
 eapply function_result;[exact HM|exact HC|exact HZ|exact HW|exact HS|exact RS| |exact BN|exact BF|exact BG|exact BV].
 exact (and_right _ _ _ (ArithmeticScopeViews.node_children G AppNode (syntax_bound P) (syntax_table P) n f u (original_model G P HM) (application_scope G P r n f (binary CConversion d c) F u j U v w l s q a e HI))).
Defined.
Definition from_view G P h r n f d c F u j U v w l s q a e g
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h))
 (HI:derives G (application P r n f (binary CConversion d c) F u j U v w l s q a e))
 (HW:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [n;f;d;g]))
 (HR:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;g;c;F])) :
 derives G (result P n (binary TApp f u) v (bound l w s)).
Proof.
 pose proof (application_function G P r n f (binary CConversion d c) F u j U v w l s q a e HI) as RR.
 pose proof (ArithmeticCertificateMassBinaryView.binary_view G (carrier (mass_resource P)) (mass_table P)
 CConversion d c s (mass_model G P HM) (and_left _ _ _ RR)) as MV.
 pose proof (push 3 (carrier (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;try rewrite binary_rename in PHM;try rewrite bound_rename in PHM.
 pose proof (push 3 (carrier (mass_resource P)) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH;cbn [map rename_term] in PIH;try rewrite binary_rename in PIH;try rewrite bound_rename in PIH.
 pose proof (push 3 (carrier (mass_resource P)) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;cbn [map rename_term] in PHB;try rewrite binary_rename in PHB;try rewrite bound_rename in PHB.
 pose proof (push 3 (carrier (mass_resource P)) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite application_rename in PHI;cbn [map rename_term] in PHI;try rewrite binary_rename in PHI;try rewrite bound_rename in PHI.
 pose proof (push 3 (carrier (mass_resource P)) G _ HW) as PHW;unfold ArithmeticQuantifierBlocks.raise in PHW;rewrite ArithmeticNormalizedFacts.fact_rename in PHW;cbn [map rename_term] in PHW;try rewrite binary_rename in PHW;try rewrite bound_rename in PHW.
 pose proof (push 3 (carrier (mass_resource P)) G _ HR) as PHR;unfold ArithmeticQuantifierBlocks.raise in PHR;rewrite ArithmeticNormalizedFacts.fact_rename in PHR;cbn [map rename_term] in PHR;try rewrite binary_rename in PHR;try rewrite bound_rename in PHR.
 unfold ArithmeticCertificateMassBinaryView.view in MV;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact MV].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename,binary_rename.
 eapply from_masses;[relax PHM|relax PIH|relax PHB|relax PHI| | | |].
 - eapply and_left;apply here.
 - eapply and_left;eapply and_right;apply here.
 - apply and_intro;[eapply and_left;eapply and_right;eapply and_right;apply here|relax PHW].
 - apply and_intro;[eapply and_right;eapply and_right;eapply and_right;apply here|relax PHR].
Defined.
Definition application_expand G P h r n f d c F u j U v w l s q a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h))
 (HI:derives G (application P r n f (binary CConversion d c) F u j U v w l s q a e)) :
 derives G (result P n (binary TApp f u) v (bound l w s)).
Proof.
 pose proof (expand_readback G P n f d c F HM (and_right _ _ _ (application_function G P r n f (binary CConversion d c) F u j U v w l s q a e HI))) as RV.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;try rewrite binary_rename in PHM;try rewrite bound_rename in PHM.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite before_rename,property_rename in PIH;cbn [map rename_term] in PIH;try rewrite binary_rename in PIH;try rewrite bound_rename in PIH.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula] in PHB;cbn [map rename_term] in PHB;try rewrite binary_rename in PHB;try rewrite bound_rename in PHB.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite application_rename in PHI;cbn [map rename_term] in PHI;try rewrite binary_rename in PHI;try rewrite bound_rename in PHI.
 eapply ex_elim;[exact RV|];unfold shift_formula;rewrite result_rename,bound_rename,binary_rename.
 eapply from_view;[relax PHM|relax PIH|relax PHB|relax PHI| |].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticJointReadbackApplicationExpansion.
Print Assumptions ArithmeticJointReadbackApplicationExpansion.function_result.
Print Assumptions ArithmeticJointReadbackApplicationExpansion.application_expand.
