(** The seven literal original-step clauses discharge the after-step induction. Beta uses actual original substitution; each annotated congruence restricts the induction hypothesis to its strictly smaller source child and derives all parent input fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOriginalStepProgram ArithmeticAfterStepSyntax ArithmeticAfterStepBeta ArithmeticAfterStepNode ArithmeticAfterStepNodeSyntax ArithmeticStandardCongruenceSyntax ArithmeticStandardExtensionSetup ArithmeticCountedModelBounds ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticTermNodesProgram ArithmeticTermNodesBounds ArithmeticConstructedContractInput ArithmeticBetaPrefix ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticAfterStepCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticStandardExtensionSetup.ArithmeticStandardExtensionSetup ArithmeticAfterStepSyntax.ArithmeticAfterStepSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition node_rule q (side:bool):=if side then ArithmeticOriginalStepProgram.left_rule q else ArithmeticOriginalStepProgram.right_rule q.
Lemma node_size q side : local_count (body (node_rule q side))=4.
Proof. destruct side;[apply ArithmeticOriginalStepProgram.left_size|apply ArithmeticOriginalStepProgram.right_size]. Qed.
Definition node_branch G q side B R N H S f g Q n start j s u z
 (HM:derives G (models B R N H S f g))
 (HP:derives G (before (property B R S Q (f 22) (g 6)) s))
 (HS:derives G (fact R (Succ B) Scope [n;s]))
 (HF:derives G (ArithmeticStandardProgram.fact B S n start j s))
 (HZ:derives G (ArithmeticTermNodesProgram.fact (nodes B) (f 22) s z))
 (BU:derives G (Le u B)) : branch (node_rule q side) G B R (Succ B) Q (Succ B)
 (ArithmeticOriginalStepProgram.query n s u) (result B (g 6) n start u z j).
Proof.
 pose proof (push 4 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 4 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 B G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (push 4 B G _ HF) as PF;unfold raise in PF;rewrite ArithmeticStandardProgram.fact_rename in PF.
 pose proof (push 4 B G _ HZ) as PZ;unfold raise in PZ;rewrite ArithmeticTermNodesProgram.fact_rename,nodes_rename in PZ.
 pose proof (push 4 B G _ BU) as PU;unfold raise in PU;cbn [rename_formula] in PU.
 unfold branch;rewrite node_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (node_rule q side) R (Succ B) Q (Succ B) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);ArithmeticStandardCongruenceSyntax.output q side (Var 1) (Var 2) (Var 3)] [n;s;u] 0 ltac:(destruct side;reflexivity) (here _ _)) as EN;
 pose proof (argument C (node_rule q side) R (Succ B) Q (Succ B) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);ArithmeticStandardCongruenceSyntax.output q side (Var 1) (Var 2) (Var 3)] [n;s;u] 1 ltac:(destruct side;reflexivity) (here _ _)) as ES;
 pose proof (argument C (node_rule q side) R (Succ B) Q (Succ B) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);ArithmeticStandardCongruenceSyntax.output q side (Var 1) (Var 2) (Var 3)] [n;s;u] 2 ltac:(destruct side;reflexivity) (here _ _)) as EU;
 pose proof (recursive_premise C (node_rule q side) R (Succ B) Q (Succ B) (ArithmeticOriginalStepProgram.query n s u) 0 Context
 [ArithmeticStandardCongruenceSyntax.child_context q side (Var 0);ArithmeticStandardCongruenceSyntax.child side (Var 1) (Var 2);Var 3] ltac:(destruct side;cbn;lia) ltac:(destruct side;reflexivity) (here _ _)) as STEP
 end.
 rewrite node_size in EN,ES,EU,STEP;cbn [nth] in EN,ES,EU.
 eapply (transport _ (up 4 B) (up 4 (g 6)) (Var 0) (up 4 start) (ArithmeticStandardCongruenceSyntax.output q side (Var 1) (Var 2) (Var 3)) (up 4 z) (up 4 j));[exact EN|apply eq_reflexivity|exact EU|].
 eapply (ArithmeticAfterStepNode.node _ q side (up 4 B) (up 4 R) (up 4 N) (up 4 H) (up 4 S) (fun k=>up 4 (f k)) (fun k=>up 4 (g k)) (up 4 Q) (Var 0) (up 4 start) (up 4 j) (Var 1) (Var 2) (Var 3) (up 4 z)).
 - apply under;exact PM.
 - eapply ArithmeticPrefixRules.restrict;[apply under;exact PP|eapply right_equality;[exact ES|apply reflexive]].
 - unfold ArithmeticAfterStepNodeSyntax.inputs;apply and_intro.
   + eapply two_equal;[apply symmetry;exact EN|apply symmetry;exact ES|apply under;exact PS].
   + apply and_intro.
     * eapply ArithmeticStandardBounds.transport;[apply symmetry;exact EN|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;exact ES|apply under;exact PF].
     * apply and_intro.
       -- eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact ES|apply eq_reflexivity|apply under;exact PZ].
       -- apply and_intro;[exact STEP|eapply left_equality;[apply symmetry;exact EU|apply under;exact PU]].
Defined.
Definition beta_branch G B R N H S f g Q n start j s u z
 (HM:derives G (models B R N H S f g))
 (HS:derives G (fact R (Succ B) Scope [n;s]))
 (HF:derives G (ArithmeticStandardProgram.fact B S n start j s))
 (HZ:derives G (ArithmeticTermNodesProgram.fact (nodes B) (f 22) s z)) :
 branch ArithmeticOriginalStepProgram.beta_rule G B R (Succ B) Q (Succ B)
 (ArithmeticOriginalStepProgram.query n s u) (result B (g 6) n start u z j).
Proof.
 pose proof (push 5 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 5 B G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (push 5 B G _ HF) as PF;unfold raise in PF;rewrite ArithmeticStandardProgram.fact_rename in PF.
 pose proof (push 5 B G _ HZ) as PZ;unfold raise in PZ;rewrite ArithmeticTermNodesProgram.fact_rename,nodes_rename in PZ.
 unfold branch;rewrite ArithmeticOriginalStepProgram.beta_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticOriginalStepProgram.beta_rule R (Succ B) Q (Succ B) Context
 [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);Var 4] [n;s;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticOriginalStepProgram.beta_rule R (Succ B) Q (Succ B) Context
 [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);Var 4] [n;s;u] 1 eq_refl (here _ _)) as ES;
 pose proof (argument C ArithmeticOriginalStepProgram.beta_rule R (Succ B) Q (Succ B) Context
 [Var 0;ArithmeticBetaPrefix.redex (Var 1) (Var 2) (Var 3);Var 4] [n;s;u] 2 eq_refl (here _ _)) as EU;
 pose proof (external_premise C ArithmeticOriginalStepProgram.beta_rule R (Succ B) Q (Succ B) (ArithmeticOriginalStepProgram.query n s u) 0 Substitute [Zero;Var 3;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as SUB
 end.
 rewrite ArithmeticOriginalStepProgram.beta_size in EN,ES,EU,SUB;cbn [nth] in EN,ES,EU.
 eapply (transport _ (up 5 B) (up 5 (g 6)) (Var 0) (up 5 start) (Var 4) (up 5 z) (up 5 j));[exact EN|apply eq_reflexivity|exact EU|].
 eapply (ArithmeticAfterStepBeta.contract _ (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (fun k=>up 5 (f k)) (fun k=>up 5 (g k)) (Var 0) (up 5 start) (up 5 j) (Var 1) (Var 2) (Var 3) (Var 4) (up 5 z));[apply under;exact PM| |].
 - unfold ArithmeticConstructedContractInput.inputs.
   apply and_intro;[eapply original;apply under;exact PM|].
   apply and_intro;[eapply normal;apply under;exact PM|].
   apply and_intro;[eapply head;apply under;exact PM|].
   apply and_intro;[eapply standard;apply under;exact PM|].
   apply and_intro;[eapply two_equal;[apply symmetry;exact EN|apply symmetry;exact ES|apply under;exact PS]|].
   apply and_intro;[eapply ArithmeticStandardBounds.transport;[apply symmetry;exact EN|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;exact ES|apply under;exact PF]|exact SUB].
 - eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact ES|apply eq_reflexivity|apply under;exact PZ].
Defined.

End ArithmeticAfterStepCases.
