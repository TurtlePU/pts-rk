(** Both literal weak-target clauses construct accepted original steps. Beta uses the actual original Substitute premise; function position uses strictly smaller source induction and the derived parent-to-child query inequality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStepBridgeBounds ArithmeticWeakOriginalSyntax ArithmeticOriginalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticBetaPrefix ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticWeakOriginalSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWeakOriginalSyntax.ArithmeticWeakOriginalSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition beta_branch G V R m T W U n t d u
 (HM:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U))
 (HB:derives G (Le (ArithmeticOriginalStepProgram.query n t u) W)) :
 branch ArithmeticNormalizedProgram.target_beta G V R m T (Succ V) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])
 (ArithmeticOriginalStepProgram.fact W U n t u).
Proof.
 pose proof (push 7 V G _ MO) as PM;unfold raise in PM;rewrite ArithmeticOriginalStepProgram.model_rename in PM.
 pose proof (push 7 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticOriginalStepProgram.query_rename in PB.
 unfold branch,raise;rewrite ArithmeticOriginalStepProgram.fact_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticNormalizedProgram.target_beta R m T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticNormalizedProgram.target_beta R m T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 1 eq_refl (here _ _)) as ES;
 pose proof (argument C ArithmeticNormalizedProgram.target_beta R m T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 3 eq_refl (here _ _)) as EU;
 pose proof (external_premise C ArithmeticNormalizedProgram.target_beta R m T (Succ V) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]) 3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HS
 end.
 cbn [nth] in EN,ES,EU.
 match goal with |-derives ?C _=>assert (BR:derives C (Le (ArithmeticOriginalStepProgram.query (Var 0) (ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3)) (Var 6)) (up 7 W))) by
 (eapply ArithmeticStepBridgeBounds.equal_bound;[exact EN|exact ES|exact EU|apply under;exact PB]) end.
 eapply ArithmeticFactTransport.transport with (xs:=[Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);Var 6]);[split;[exact EN|split;[exact ES|split;[exact EU|exact tt]]]|].
 eapply ArithmeticOriginalStepProgram.beta;[apply under;exact PM|exact HS|exact BR].
Defined.
Definition function_branch G V R m T W U n t d u
 (HM:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U))
 (HP:derives G (before (property V T W U) t))
 (HB:derives G (Le (ArithmeticOriginalStepProgram.query n t u) W)) :
 branch ArithmeticNormalizedProgram.target_function G V R m T (Succ V) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])
 (ArithmeticOriginalStepProgram.fact W U n t u).
Proof.
 pose proof (push 5 V G _ MO) as PM;unfold raise in PM;rewrite ArithmeticOriginalStepProgram.model_rename in PM.
 pose proof (push 5 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticOriginalStepProgram.query_rename in PB.
 pose proof (push 5 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;rewrite ArithmeticOriginalStepProgram.fact_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticNormalizedProgram.target_function R m T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticNormalizedProgram.target_function R m T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 1 eq_refl (here _ _)) as ES;
 pose proof (argument C ArithmeticNormalizedProgram.target_function R m T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C ArithmeticNormalizedProgram.target_function R m T (Succ V) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS
 end.
 cbn [nth] in EN,ES,EU.
 match goal with |-derives ?C _=>assert (BR:derives C (Le (ArithmeticOriginalStepProgram.query (Var 0) (binary TApp (Var 1) (Var 2)) (binary TApp (Var 4) (Var 2))) (up 5 W))) by
 (eapply ArithmeticStepBridgeBounds.equal_bound;[exact EN|exact ES|exact EU|apply under;exact PB]) end.
 eapply ArithmeticFactTransport.transport with (xs:=[Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 4) (Var 2)]);[split;[exact EN|split;[exact ES|split;[exact EU|exact tt]]]|].
 eapply (ArithmeticOriginalStepProgram.left _ AppNode);[apply under;exact PM| |exact BR].
 eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ES|apply first_bound]]|exact HS|].
 eapply transitive;[apply (ArithmeticStepBridgeBounds.first_call _ Context AppNode)|exact BR].
Defined.

End ArithmeticWeakOriginalSteps.
