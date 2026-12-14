(** The weak clause uses the proved WeakTarget/original-step bridge. One shared structural proof translates all six annotated normal-step congruences, retaining the target model and deriving child capacity from the actual parent query bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStepBridgeBounds ArithmeticNormalOriginalSyntax ArithmeticWeakOriginal ArithmeticOriginalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalStepProgram ArithmeticNormalStepExclusion ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticNormalOriginalSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalOriginalSyntax.ArithmeticNormalOriginalSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.

Definition weak_branch G B R m N V Q W U n t u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U))
 (HB:derives G (Le (ArithmeticOriginalStepProgram.query n t u) W)) :
 branch ArithmeticNormalStepProgram.weak_rule G V N (Succ B) Q (Succ V) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;u])
 (ArithmeticOriginalStepProgram.fact W U n t u).
Proof.
 pose proof (push 4 V G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 4 V G _ MO) as PO;unfold raise in PO;rewrite ArithmeticOriginalStepProgram.model_rename in PO.
 pose proof (push 4 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticOriginalStepProgram.query_rename in PB.
 unfold branch;rewrite ArithmeticNormalStepProgram.weak_size;unfold raise;rewrite ArithmeticOriginalStepProgram.fact_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticNormalStepProgram.weak_rule N (Succ B) Q (Succ V) Context [Var 0;Var 1;Var 3] [n;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticNormalStepProgram.weak_rule N (Succ B) Q (Succ V) Context [Var 0;Var 1;Var 3] [n;t;u] 1 eq_refl (here _ _)) as ES;
 pose proof (argument C ArithmeticNormalStepProgram.weak_rule N (Succ B) Q (Succ V) Context [Var 0;Var 1;Var 3] [n;t;u] 2 eq_refl (here _ _)) as EU;
 pose proof (external_premise C ArithmeticNormalStepProgram.weak_rule N (Succ B) Q (Succ V) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;u]) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 cbn [nth] in EN,ES,EU.
 eapply ArithmeticFactTransport.transport with (xs:=[Var 0;Var 1;Var 3]);[split;[exact EN|split;[exact ES|split;[exact EU|exact tt]]]|].
 eapply ArithmeticWeakOriginal.translate;[apply under;exact PN|apply under;exact PO|exact HW|].
 eapply ArithmeticStepBridgeBounds.equal_bound;[exact EN|exact ES|exact EU|apply under;exact PB].
Defined.
Definition node_branch G q side B R m N V Q W U n t u
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U))
 (HP:derives G (before (property V Q W U) t))
 (HB:derives G (Le (ArithmeticOriginalStepProgram.query n t u) W)) :
 branch (ArithmeticNormalStepExclusion.node_rule q side) G V N (Succ B) Q (Succ V) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;u])
 (ArithmeticOriginalStepProgram.fact W U n t u).
Proof.
 pose proof (push 4 V G _ MO) as PO;unfold raise in PO;rewrite ArithmeticOriginalStepProgram.model_rename in PO.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticOriginalStepProgram.query_rename in PB.
 unfold branch;rewrite ArithmeticNormalStepExclusion.node_size;unfold raise;rewrite ArithmeticOriginalStepProgram.fact_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) Q (Succ V) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;t;u] 0 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as EN;
 pose proof (argument C (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) Q (Succ V) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;t;u] 1 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as ES;
 pose proof (argument C (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) Q (Succ V) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;t;u] 2 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as EU;
 pose proof (recursive_premise C (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) Q (Succ V) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;u]) 0 Context
 [ArithmeticNormalStepExclusion.child_context q side;ArithmeticNormalStepExclusion.child side;Var 3] ltac:(destruct side,q;cbn;lia) ltac:(destruct side,q;reflexivity) (here _ _)) as HS
 end.
 rewrite ArithmeticNormalStepExclusion.node_size in EN,ES,EU,HS;cbn [ArithmeticNormalStepExclusion.node_arguments nth] in EN,ES,EU.
 match goal with |-derives ?C _=>assert (BR:derives C (Le (ArithmeticOriginalStepProgram.query (Var 0) (binary (tag q) (Var 1) (Var 2)) (binary (tag q) (if side then Var 3 else Var 1) (if side then Var 2 else Var 3))) (up 4 W))) by
 (eapply ArithmeticStepBridgeBounds.equal_bound;[exact EN|exact ES|exact EU|apply under;exact PB]) end.
 match goal with |-derives ?C _=>assert (CH:derives C (ArithmeticOriginalStepProgram.fact (up 4 W) (up 4 U) (ArithmeticNormalStepExclusion.child_context q side) (ArithmeticNormalStepExclusion.child side) (Var 3))) end.
 { eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ES|destruct side;[apply first_bound|apply second_bound]]]|exact HS|].
   eapply transitive;[|exact BR]. destruct side;[apply (ArithmeticStepBridgeBounds.first_call _ Context q)|apply (ArithmeticStepBridgeBounds.second_call _ Context q)]. }
 eapply ArithmeticFactTransport.transport with (xs:=ArithmeticNormalStepExclusion.node_arguments q side);[split;[exact EN|split;[exact ES|split;[exact EU|exact tt]]]|].
 destruct side;[eapply ArithmeticOriginalStepProgram.left|eapply ArithmeticOriginalStepProgram.right];[apply under;exact PO|exact CH|exact BR|apply under;exact PO|exact CH|exact BR].
Defined.

End ArithmeticNormalOriginalSteps.
