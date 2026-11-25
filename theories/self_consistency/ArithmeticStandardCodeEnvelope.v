(** Structural descent preserves code/scope; one reserved clock step rebuilds an annotated constructor. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSyntax ArithmeticScopeViews ArithmeticRawExponentBudget.
From PTSrk.SelfConsistency Require Import ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticSubstitutionCodeEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSetup ArithmeticWeakTargetNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSyntax ArithmeticWeakTargetNodeValues.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeBeta ArithmeticOriginalStepCodeNodes ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSteps.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepProgram.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeEnvelope ArithmeticNormalStepProgram ArithmeticNormalOriginal.
From PTSrk.SelfConsistency Require Import ArithmeticNormalStepCodeEnvelope ArithmeticAffineIterationEnvelope ArithmeticFixedNormalStepScope ArithmeticScopeModelRecovery ArithmeticWeakTargetCodeSetup.
From PTSrk.SelfConsistency Require Import ArithmeticUniformNormalCodeStep ArithmeticNumeralDeductions ArithmeticTreeCodes.
Module ArithmeticStandardCodeEnvelope.

Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticSubstitutionCodeSetup.ArithmeticSubstitutionCodeSetup.
Import ArithmeticSubstitutionCodeSyntax.ArithmeticSubstitutionCodeSyntax.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticOriginalStepCodeSetup.ArithmeticOriginalStepCodeSetup.
Import ArithmeticOriginalStepCodeSyntax.ArithmeticOriginalStepCodeSyntax.
Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Import ArithmeticOriginalStepCodeSteps.ArithmeticOriginalStepCodeSteps.
Import ArithmeticUniformNormalCodeStep.ArithmeticUniformNormalCodeStep ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition add_four G t : derives G (Eq (Add t (numeral 4)) (Succ (Succ (Succ (Succ t))))).
Proof. do 4 (eapply transitivity;[apply arithmetic,addition_successor|apply successor]);apply arithmetic,addition_zero. Defined.
Definition pair_allowance G a e i (HA:derives G (Le (numeral 3) a)) :
 derives G (Le (level 2 (ArithmeticAffineIterationEnvelope.value a e i))
 (ArithmeticAffineIterationEnvelope.value a e (Succ i))).
Proof.
 eapply transitive;[apply ArithmeticReplacementCodeBudget.binary_gain|].
 apply ArithmeticReplacementCodeBudget.monotone.
 eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
 eapply left_equality;[apply add_four|].
 apply ArithmeticAdditionOrder.right_monotone,successor_monotone;exact HA.
Defined.
Definition rate_floor G K S (HS:derives G (Le (Succ Zero) S)) : derives G (Le (numeral 3) (rate K S)).
Proof.
 eapply transitive;[|apply ArithmeticRawExponentBudget.factor_right;exact HS].
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition value_floor G K S e i (HE:derives G (Le (numeral 5) e)) : derives G (Le (numeral 5) (value K S e i)).
Proof. eapply transitive;[exact HE|apply ArithmeticReplacementCodeBudget.input_lower]. Defined.
Definition node G q K S e i a b
 (HS:derives G (Le (Succ Zero) S)) (HE:derives G (Le (numeral 5) e))
 (HA:derives G (envelope (value K S e i) a)) (HB:derives G (envelope (value K S e i) b)) :
 derives G (envelope (value K S e (Succ i)) (binary (tag q) a b)).
Proof.
 eapply enlarge;[apply pair_allowance,rate_floor;exact HS|].
 apply pair_envelope.
 - eapply enlarge;[apply next_increases|].
   apply small_literal;[destruct q;cbn [tag tag_number];lia|apply value_floor;exact HE].
 - apply pair_envelope;[exact HA|exact HB].
Defined.
Definition node_before G q K S e i j l a b
 (HS:derives G (Le (Succ Zero) S)) (HE:derives G (Le (numeral 5) e))
 (HI:derives G (Le (Succ i) l)) (HJ:derives G (Le (Succ j) l))
 (HA:derives G (envelope (value K S e i) a)) (HB:derives G (envelope (value K S e j) b)) :
 derives G (envelope (value K S e l) (binary (tag q) a b)).
Proof.
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G i j)| |].
 - eapply enlarge;[apply ArithmeticAffineIterationEnvelope.monotone;relax HJ|].
   eapply node;[relax HS|relax HE| |relax HB].
   eapply enlarge;[apply ArithmeticAffineIterationEnvelope.monotone;apply here|relax HA].
 - eapply enlarge;[apply ArithmeticAffineIterationEnvelope.monotone;relax HI|].
   eapply node;[relax HS|relax HE|relax HA|].
   eapply enlarge;[apply ArithmeticAffineIterationEnvelope.monotone;apply forget_successor,here|relax HB].
Defined.
Definition first G q K S e i a b (HE:derives G (envelope (value K S e i) (binary (tag q) a b))) :
 derives G (envelope (value K S e i) a).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,forget_successor,first_bound|exact HE]. Defined.
Definition second G q K S e i a b (HE:derives G (envelope (value K S e i) (binary (tag q) a b))) :
 derives G (envelope (value K S e i) b).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,forget_successor,second_bound|exact HE]. Defined.
Definition children G q B R K S e i n a b
 (MR:derives G (model B R (Succ B)))
 (HE:derives G (entry B R K S e i n (binary (tag q) a b))) :
 derives G (And (entry B R K S e i n a) (entry B R K S e i (ArithmeticBinaryConstructors.next q n) b)).
Proof.
 pose proof (ArithmeticScopeViews.node_children G q B R n a b MR (and_left _ _ _ HE)) as SC.
 apply and_intro;apply and_intro;
 [eapply and_left;exact SC|eapply first;eapply and_right;exact HE|
 eapply and_right;exact SC|eapply second;eapply and_right;exact HE].
Defined.
End ArithmeticStandardCodeEnvelope.
Print Assumptions ArithmeticStandardCodeEnvelope.node.
Print Assumptions ArithmeticStandardCodeEnvelope.children.
Print Assumptions ArithmeticStandardCodeEnvelope.node_before.
