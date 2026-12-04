(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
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
Module ArithmeticJointReadbackStructural.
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

Definition count_children_values G P q a x y s
 (HM:derives G (conditions P))
 (HS:derives G (Le s (Exp a)))
 (HT:derives G (ArithmeticTermNodesProgram.fact (count_bound P) (count_table P) (binary (tag q) x y) s)) :
 derives G (And (counted P a x) (counted P a y)).
Proof.
 pose proof (push 2 (count_bound P) G _ HS) as PS;unfold ArithmeticQuantifierBlocks.raise in PS;cbn [rename_formula rename_term] in PS.
 pose proof (ArithmeticTermNodesViews.node_view G q (count_bound P) (count_table P) x y s (node_model G P HM) HT) as HV.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite !counted_rename.
 apply and_intro;eapply ArithmeticBoundedTermNodes.introduce.
 - eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|].
   eapply left_equality;[eapply and_left;apply here|relax PS].
 - eapply and_left;eapply and_right;apply here.
 - eapply transitive;[apply ArithmeticReadbackMassConstructors.join_right|].
   eapply left_equality;[eapply and_left;apply here|relax PS].
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition count_children G P q a x y (HM:derives G (conditions P))
 (HT:derives G (counted P a (binary (tag q) x y))) : derives G (And (counted P a x) (counted P a y)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 eapply ex_elim;[exact HT|];unfold shift_formula;cbn [rename_formula];rewrite !counted_rename.
 match goal with |-derives (?F::?G) _=>pose proof (and_right _ _ _ (here G F)) as HC end.
 unfold shift_term in HC;rewrite binary_rename in HC;unfold shift_term;rewrite binary_rename.
 eapply count_children_values;[relax PM|eapply and_left;apply here|exact HC].
Defined.
Definition count_pair_bound G b i j (HB:derives G (Le (ArithmeticTreeCodes.numeral 2) b))
 (HI:derives G (Le i (Exp b))) (HJ:derives G (Le j (Exp b))) :
 derives G (Le (Succ (Add i j)) (Exp (twice b))).
Proof.
 eapply transitive;[exact (ArithmeticReadbackMassLinear.coefficient G (Exp b) 1 1 i j
 (ArithmeticDigitBounds.positive G b) (ArithmeticReadbackMassLinear.one_coefficient G (Exp b) i HI)
 (ArithmeticReadbackMassLinear.one_coefficient G (Exp b) j HJ))|].
 eapply transitive;[apply ArithmeticProductComparison.left_monotone|apply ArithmeticReadbackRawReserve.product_count;apply reflexive].
 eapply transitive;[apply successor_monotone;exact HB|apply ArithmeticExponentLaws.lower].
Defined.
Definition count_node_values G P q b x y i j
 (HM:derives G (conditions P)) (HB:derives G (Le (ArithmeticTreeCodes.numeral 2) b))
 (BQ:derives G (Le (ArithmeticTermNodesProgram.query (binary (tag q) x y) (Exp (twice b))) (count_bound P)))
 (BI:derives G (Le i (Exp b))) (BJ:derives G (Le j (Exp b)))
 (HI:derives G (ArithmeticTermNodesProgram.fact (count_bound P) (count_table P) x i))
 (HJ:derives G (ArithmeticTermNodesProgram.fact (count_bound P) (count_table P) y j)) :
 derives G (counted P (twice b) (binary (tag q) x y)).
Proof.
 pose proof (count_pair_bound G b i j HB BI BJ) as BS.
 eapply ArithmeticBoundedTermNodes.introduce;[exact BS|].
 eapply ArithmeticTermNodesProgram.node;[exact (node_model G P HM)|exact HI|exact HJ|].
 eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|exact BS]|exact BQ].
Defined.
Definition count_node_left G P q b x y i
 (HM:derives G (conditions P)) (HB:derives G (Le (ArithmeticTreeCodes.numeral 2) b))
 (BQ:derives G (Le (ArithmeticTermNodesProgram.query (binary (tag q) x y) (Exp (twice b))) (count_bound P)))
 (BI:derives G (Le i (Exp b)))
 (HI:derives G (ArithmeticTermNodesProgram.fact (count_bound P) (count_table P) x i))
 (HJ:derives G (counted P b y)) : derives G (counted P (twice b) (binary (tag q) x y)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HB) as PB;cbn [rename_formula rename_term] in PB.
 pose proof (renaming _ _ Datatypes.S BQ) as PQ;cbn [rename_formula] in PQ;rewrite ArithmeticTermNodesRecovery.query_rename,binary_rename in PQ.
 pose proof (renaming _ _ Datatypes.S BI) as PI;cbn [rename_formula rename_term] in PI.
 pose proof (renaming _ _ Datatypes.S HI) as PF;rewrite ArithmeticTermNodesProgram.fact_rename in PF.
 eapply ex_elim;[exact HJ|];unfold shift_formula;rewrite counted_rename,binary_rename.
 eapply count_node_values;[relax PM|relax PB|relax PQ|relax PI|eapply and_left;apply here|relax PF|eapply and_right;apply here].
Defined.
Definition count_node G P q b x y
 (HM:derives G (conditions P)) (HB:derives G (Le (ArithmeticTreeCodes.numeral 2) b))
 (BQ:derives G (Le (ArithmeticTermNodesProgram.query (binary (tag q) x y) (Exp (twice b))) (count_bound P)))
 (HI:derives G (counted P b x)) (HJ:derives G (counted P b y)) :
 derives G (counted P (twice b) (binary (tag q) x y)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HB) as PB;cbn [rename_formula rename_term] in PB.
 pose proof (renaming _ _ Datatypes.S BQ) as PQ;cbn [rename_formula] in PQ;rewrite ArithmeticTermNodesRecovery.query_rename,binary_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HJ) as PY;rewrite counted_rename in PY.
 eapply ex_elim;[exact HI|];unfold shift_formula;rewrite counted_rename,binary_rename.
 eapply count_node_left;[relax PM|relax PB|relax PQ|eapply and_left;apply here|eapply and_right;apply here|relax PY].
Defined.
Definition code_map G P t (HM:derives G (conditions P)) (HT:derives G (Le t (Exp (code_log P)))) :
 derives G (Le t (map_bound P)).
Proof.
 eapply transitive;[exact HT|].
 eapply transitive;[exact (call_field G (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope)
 [context_limit P;context_limit P;Exp (code_log P)] 2)|].
 exact (ArithmeticReplacementCodeSetup.scope_capacity G _ _ _ _ _ (raw_models G P HM)).
Defined.
Definition count_head G P t b (HM:derives G (conditions P))
 (HT:derives G (Le t (Exp (code_log P)))) (HB:derives G (Le b (nodes P))) :
 derives G (Le (ArithmeticTermNodesProgram.query t b) (count_bound P)).
Proof.
 eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone|exact (ArithmeticEnvironmentNodesSetup.node_capacity G _ (worker_conditions G P HM))].
 - eapply transitive;[exact (code_map G P t HM HT)|apply ArithmeticDigitBounds.extend_left].
 - exact HB.
Defined.
Definition pair_exponent G h e s (HS:derives G (Le (Succ Zero) s)) :
 derives G (Le (ArithmeticCallEnvelope.level 2 e) (ArithmeticReplacementCodeBudget.budget h e s)).
Proof.
 eapply transitive with (t:=ArithmeticCallEnvelope.level 2 (ArithmeticReplacementCodeBudget.gain Zero e)).
 - apply ArithmeticCallEnvelope.level_monotone,ArithmeticReplacementCodeBudget.input_lower.
 - eapply transitive;[apply ArithmeticReplacementCodeBudget.binary_gain|].
   apply ArithmeticReplacementCodeBudget.monotone.
   eapply transitive;[|apply ArithmeticRawExponentBudget.factor_right;exact HS].
   eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
   change (derives G (Le (ArithmeticTreeCodes.numeral 4) (ArithmeticTreeCodes.numeral 8))).
   apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition node_envelope G q e x y
 (HE:derives G (Le (ArithmeticTreeCodes.numeral 5) e))
 (HA:derives G (ArithmeticPairEnvelope.envelope e x)) (HB:derives G (ArithmeticPairEnvelope.envelope e y)) :
 derives G (ArithmeticPairEnvelope.envelope (ArithmeticCallEnvelope.level 2 e) (binary (tag q) x y)).
Proof.
 apply ArithmeticPairEnvelope.pair_envelope.
 - eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.next_increases|].
   apply ArithmeticCallEnvelope.small_literal;[destruct q;cbn;lia|exact HE].
 - apply ArithmeticPairEnvelope.pair_envelope;assumption.
Defined.
Definition twice_floor G a (HA:derives G (Le (Succ Zero) a)) : derives G (Le (ArithmeticTreeCodes.numeral 2) (twice a)).
Proof.
 eapply left_equality;[exact (ArithmeticNumeralDeductions.add 1 1 G)|].
 apply ArithmeticAdditionOrder.monotone;exact HA.
Defined.
End ArithmeticJointReadbackStructural.
Print Assumptions ArithmeticJointReadbackStructural.count_children.
Print Assumptions ArithmeticJointReadbackStructural.count_node.
