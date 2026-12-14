(** Assemble annotated binder readback from both actual child certificates.
    The product case also constructs its required atomic wrapper. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesPreservation.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackNodeCases.
Module ArithmeticJointReadbackBinderAssembly.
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

Definition node (lam:bool):=if lam then LamNode else PiNode.
Definition node_mass (lam:bool) z x y:=if lam then ArithmeticReadbackMassConstructors.binary_mass z x y
 else ArithmeticReadbackMassConstructors.unary_mass (Succ (atom CVar)) (ArithmeticReadbackMassConstructors.binary_mass z x y).
Lemma node_mass_rename lam z x y rho : rename_term rho (node_mass lam z x y)=node_mass lam
 (rename_term rho z) (rename_term rho x) (rename_term rho y).
Proof. destruct lam;reflexivity. Qed.
Definition node_mass_bound G lam l w s z p q wi wj x y
 (HL:derives G (Le (ArithmeticTreeCodes.numeral 8) l))
 (HW:derives G (Le (Succ (Add wi wj)) w))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p q) s))
 (HLEFT:derives G (Le x (bound l wi p))) (HY:derives G (Le y (bound l wj q))) :
 derives G (Le (node_mass lam z x y) (bound l w s)).
Proof.
 assert (BA:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z x y) (bound l (Add wi wj) s))).
 { eapply transitive;[apply ArithmeticReadbackMassConstructors.binary_budget|apply bound_monotone;[apply reflexive|apply reflexive|exact HS]].
   - eapply transitive;[exact HLEFT|apply bound_monotone;[apply reflexive|apply ArithmeticAdditionCancellation.extend_right|apply reflexive]].
   - eapply transitive;[exact HY|apply bound_monotone;[apply reflexive|apply ArithmeticDigitBounds.extend_left|apply reflexive]]. }
 destruct lam.
 - eapply transitive;[exact BA|apply bound_monotone;[apply reflexive|apply forget_successor;exact HW|apply reflexive]].
 - assert (PS:derives G (Le (Succ Zero) s)) by
   (eapply transitive;[apply successor_monotone,zero|exact HS]).
   assert (PB:derives G (Le (Succ Zero) (bound l (Add wi wj) s))) by
   (apply ArithmeticReadbackRecursionFuel.positive_fuel;exact PS).
   eapply transitive with (t:=Mul (ArithmeticTreeCodes.numeral 24) (bound l (Add wi wj) s)).
   + eapply (ArithmeticReadbackMassLinear.coefficient G (bound l (Add wi wj) s) 22 1);
     [exact PB|apply factor_right;exact PB|apply ArithmeticReadbackMassLinear.one_coefficient;exact BA].
   + eapply transitive;[|apply bound_monotone;[apply reflexive|exact HW|apply reflexive]].
     eapply transitive;[|apply ArithmeticReadbackMassLinear.scale_step;exact HL].
     apply ArithmeticProductComparison.left_monotone,ArithmeticNumeralDeductions.order;lia.
Defined.
Definition node_values G P lam l w s a e n k x y xv yv z p q wi wj dx dy sx sy
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n k))
 (HW:derives G (Le (Succ (Add wi wj)) w))
 (HZ:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P)
 (atom (ArithmeticReadbackNodeCases.certificate_tag (node lam))) z))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p q) s))
 (HLEFT:derives G (Le sx (bound l wi p)))
 (RX:derives G (read P ArithmeticNormalizedProgram.ReadN n x dx xv sx))
 (HY:derives G (Le sy (bound l wj q)))
 (RY:derives G (read P ArithmeticNormalizedProgram.ReadN (Succ n) y dy yv sy))
 (BN:derives G (Le n (endpoint P)))
 (BT:derives G (Le (binary (tag (node lam)) x y) (endpoint P)))
 (BV:derives G (Le (binary (tag (node lam)) xv yv) (endpoint P))) :
 derives G (result P n (binary (tag (node lam)) x y) (binary (tag (node lam)) xv yv) (bound l w s)).
Proof.
 pose proof (node_mass_bound G lam l w s z p q wi wj sx sy (common_log_floor G P l w s a e n k HC) HW HS HLEFT HY) as HB.
 assert (BM:derives G (Le (node_mass lam z sx sy) (mass_limit (mass_resource P)))) by
 (eapply transitive;[exact HB|exact (output_mass G P l w s a e n k HC)]).
 destruct lam.
 - eapply result_from_read;[exact HM|exact HC|exact HB|].
   eapply (ArithmeticReadbackSupportAssembly.node G LamNode);
   [exact (mass_model G P HM)|exact (normal_model G P HM)|exact (assembly_capacity G P HM)|exact HZ|exact RX|exact RY|exact BM|exact BN|exact BT|exact BV].
 - eapply result_from_read;[exact HM|exact HC|exact HB|].
   eapply ArithmeticReadbackSupportAssembly.atomic;
   [exact (mass_model G P HM)|exact (normal_model G P HM)|exact (assembly_capacity G P HM)| | |exact BM|exact BN|exact BT|exact BV].
   + apply ArithmeticReadbackMassConstructors.tag_fact;[exact (mass_model G P HM)|].
     eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact BM].
   + eapply (ArithmeticReadbackSupportAssembly.node G PiNode);
     [exact (mass_model G P HM)|exact (normal_model G P HM)|exact (assembly_capacity G P HM)|exact HZ|exact RX|exact RY| |exact BN|exact BT|exact BV].
     eapply transitive;[apply ArithmeticReadbackMassConstructors.join_right|exact BM].
Defined.
Lemma mass_tag_rename P tg z rho : rename_formula rho
 (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P) (atom tg) z)=
 ArithmeticCertificateMassProgram.fact (carrier (mass_resource (rename_parameters rho P)))
 (mass_table (rename_parameters rho P)) (atom tg) (rename_term rho z).
Proof. rewrite ArithmeticCertificateMassProgram.fact_rename,carrier_rename;unfold atom;rewrite numeral_rename;reflexivity. Qed.
Definition node_left G P lam l w s a e n k x y xv yv z p q wi wj dx sx
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n k))
 (HW:derives G (Le (Succ (Add wi wj)) w))
 (HZ:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P)
 (atom (ArithmeticReadbackNodeCases.certificate_tag (node lam))) z))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p q) s))
 (HLEFT:derives G (Le sx (bound l wi p)))
 (RX:derives G (read P ArithmeticNormalizedProgram.ReadN n x dx xv sx))
 (RY:derives G (result P (Succ n) y yv (bound l wj q)))
 (BN:derives G (Le n (endpoint P)))
 (BT:derives G (Le (binary (tag (node lam)) x y) (endpoint P)))
 (BV:derives G (Le (binary (tag (node lam)) xv yv) (endpoint P))) :
 derives G (result P n (binary (tag (node lam)) x y) (binary (tag (node lam)) xv yv) (bound l w s)).
Proof.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HC) as PHC;unfold ArithmeticQuantifierBlocks.raise in PHC;rewrite common_rename in PHC;try rewrite !binary_rename in PHC;try rewrite !bound_rename in PHC.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HW) as PHW;unfold ArithmeticQuantifierBlocks.raise in PHW;cbn [rename_formula rename_term] in PHW;try rewrite !binary_rename in PHW;try rewrite !bound_rename in PHW.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HZ) as PHZ;unfold ArithmeticQuantifierBlocks.raise in PHZ;rewrite mass_tag_rename in PHZ;try rewrite !binary_rename in PHZ;try rewrite !bound_rename in PHZ.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HS) as PHS;unfold ArithmeticQuantifierBlocks.raise in PHS;cbn [rename_formula rename_term] in PHS;try rewrite !binary_rename in PHS;try rewrite !bound_rename in PHS.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HLEFT) as PHX;unfold ArithmeticQuantifierBlocks.raise in PHX;cbn [rename_formula] in PHX;try rewrite !binary_rename in PHX;try rewrite !bound_rename in PHX.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ RX) as PRX;unfold ArithmeticQuantifierBlocks.raise in PRX;rewrite read_rename in PRX;try rewrite !binary_rename in PRX;try rewrite !bound_rename in PRX.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BN) as PBN;unfold ArithmeticQuantifierBlocks.raise in PBN;cbn [rename_formula] in PBN;try rewrite !binary_rename in PBN;try rewrite !bound_rename in PBN.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BT) as PBT;unfold ArithmeticQuantifierBlocks.raise in PBT;cbn [rename_formula] in PBT;try rewrite !binary_rename in PBT;try rewrite !bound_rename in PBT.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BV) as PBV;unfold ArithmeticQuantifierBlocks.raise in PBV;cbn [rename_formula] in PBV;try rewrite !binary_rename in PBV;try rewrite !bound_rename in PBV.
 unfold result,ArithmeticReadbackSupportSyntax.certificate in RY;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact RY].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename,!binary_rename.
 eapply node_values;[relax PHM|relax PHC|relax PHW|relax PHZ|relax PHS|relax PHX|relax PRX|eapply and_left;apply here|eapply and_right;apply here|relax PBN|relax PBT|relax PBV].
Defined.
Definition node_result G P lam l w s a e n k x y xv yv z p q wi wj
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n k))
 (HW:derives G (Le (Succ (Add wi wj)) w))
 (HZ:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P)
 (atom (ArithmeticReadbackNodeCases.certificate_tag (node lam))) z))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p q) s))
 (RX:derives G (result P n x xv (bound l wi p)))
 (RY:derives G (result P (Succ n) y yv (bound l wj q)))
 (BN:derives G (Le n (endpoint P)))
 (BT:derives G (Le (binary (tag (node lam)) x y) (endpoint P)))
 (BV:derives G (Le (binary (tag (node lam)) xv yv) (endpoint P))) :
 derives G (result P n (binary (tag (node lam)) x y) (binary (tag (node lam)) xv yv) (bound l w s)).
Proof.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HC) as PHC;unfold ArithmeticQuantifierBlocks.raise in PHC;rewrite common_rename in PHC;try rewrite !binary_rename in PHC;try rewrite !bound_rename in PHC.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HW) as PHW;unfold ArithmeticQuantifierBlocks.raise in PHW;cbn [rename_formula rename_term] in PHW;try rewrite !binary_rename in PHW;try rewrite !bound_rename in PHW.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HZ) as PHZ;unfold ArithmeticQuantifierBlocks.raise in PHZ;rewrite mass_tag_rename in PHZ;try rewrite !binary_rename in PHZ;try rewrite !bound_rename in PHZ.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HS) as PHS;unfold ArithmeticQuantifierBlocks.raise in PHS;cbn [rename_formula rename_term] in PHS;try rewrite !binary_rename in PHS;try rewrite !bound_rename in PHS.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ RY) as PRY;unfold ArithmeticQuantifierBlocks.raise in PRY;rewrite result_rename in PRY;try rewrite !binary_rename in PRY;try rewrite !bound_rename in PRY.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BN) as PBN;unfold ArithmeticQuantifierBlocks.raise in PBN;cbn [rename_formula] in PBN;try rewrite !binary_rename in PBN;try rewrite !bound_rename in PBN.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BT) as PBT;unfold ArithmeticQuantifierBlocks.raise in PBT;cbn [rename_formula] in PBT;try rewrite !binary_rename in PBT;try rewrite !bound_rename in PBT.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BV) as PBV;unfold ArithmeticQuantifierBlocks.raise in PBV;cbn [rename_formula] in PBV;try rewrite !binary_rename in PBV;try rewrite !bound_rename in PBV.
 unfold result,ArithmeticReadbackSupportSyntax.certificate in RX;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact RX].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename,!binary_rename.
 eapply node_left;[relax PHM|relax PHC|relax PHW|relax PHZ|relax PHS|eapply and_left;apply here|eapply and_right;apply here|relax PRY|relax PBN|relax PBT|relax PBV].
Defined.
End ArithmeticJointReadbackBinderAssembly.
Print Assumptions ArithmeticJointReadbackBinderAssembly.node_mass_bound.
Print Assumptions ArithmeticJointReadbackBinderAssembly.node_result.
