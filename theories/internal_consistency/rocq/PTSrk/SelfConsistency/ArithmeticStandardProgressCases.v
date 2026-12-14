(** Discharge the five literal Standard clauses. Target constructor equalities transport the exact bounded induction prefix and actual normal certificate; no native Standard reconstruction is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgressSyntax ArithmeticStandardProgressSetup ArithmeticStandardProgressHead ArithmeticStandardProgressNode ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticStandardViews ArithmeticStandardBounds ArithmeticScopeConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticStandardProgressCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardProgressSyntax.ArithmeticStandardProgressSyntax ArithmeticStandardProgressSetup.ArithmeticStandardProgressSetup ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.

Lemma leaf_size variable : local_count (body (ArithmeticStandardProgram.leaf (leaf_tag variable)))=4.
Proof. destruct variable;reflexivity. Qed.
Definition leaf_branch G variable B R m N H S K D Q n t j u
 (HM:derives G (models B R m N H S K D Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j u)) :
 branch (ArithmeticStandardProgram.leaf (leaf_tag variable)) G B H (Succ B) S (Succ B)
 (ArithmeticStandardProgram.query n t j u) (result B D Q n t j u).
Proof.
 pose proof (push 4 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 4 B G _ HF) as PF;unfold raise in PF;rewrite ArithmeticStandardProgram.fact_rename in PF.
 unfold branch;rewrite leaf_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardProgram.leaf (leaf_tag variable)) H (Succ B) S (Succ B) Context
 [Var 0;Var 1;Var 2;unary (leaf_tag variable) (Var 3)] [n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (ArithmeticStandardProgram.leaf (leaf_tag variable)) H (Succ B) S (Succ B) Context
 [Var 0;Var 1;Var 2;unary (leaf_tag variable) (Var 3)] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C (ArithmeticStandardProgram.leaf (leaf_tag variable)) H (Succ B) S (Succ B) Context
 [Var 0;Var 1;Var 2;unary (leaf_tag variable) (Var 3)] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C (ArithmeticStandardProgram.leaf (leaf_tag variable)) H (Succ B) S (Succ B) Context
 [Var 0;Var 1;Var 2;unary (leaf_tag variable) (Var 3)] [n;t;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (external_premise C (ArithmeticStandardProgram.leaf (leaf_tag variable)) H (Succ B) S (Succ B)
 (ArithmeticStandardProgram.query n t j u) 0 Context [Var 0;Var 1;Var 2;unary (leaf_tag variable) (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)) as HH
 end.
 rewrite leaf_size in EN,ET,EJ,EU,HH;cbn [nth] in EN,ET,EJ,EU.
 eapply (transport _ (up 4 B) (up 4 D) (up 4 Q) (Var 0) (Var 1) (Var 2) (unary (leaf_tag variable) (Var 3)));[exact EN|exact ET|exact EJ|exact EU|].
 eapply (ArithmeticStandardProgressHead.leaf _ variable);[apply under;exact PM| |exact HH].
 eapply ArithmeticStandardBounds.transport;[apply symmetry;exact EN|apply symmetry;exact ET|apply symmetry;exact EJ|apply symmetry;exact EU|apply under;exact PF].
Defined.
Definition node_branch G q B R m N H S K D Q n t j u
 (HM:derives G (models B R m N H S K D Q))
 (HP:derives G (before (property B N S D Q) u))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j u))
 (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;u])) :
 branch (ArithmeticStandardViews.node_rule q) G B H (Succ B) S (Succ B)
 (ArithmeticStandardProgram.query n t j u) (result B D Q n t j u).
Proof.
 pose proof (push 9 B G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 9 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 9 B G _ HF) as PF;unfold raise in PF;rewrite ArithmeticStandardProgram.fact_rename in PF.
 pose proof (push 9 B G _ HN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.fact_rename in PN;cbn [map rename_term] in PN.
 unfold branch;rewrite ArithmeticStandardViews.node_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardViews.node_rule q) H (Succ B) S (Succ B) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 3 ltac:(destruct q;reflexivity) (here _ _)) as EU
 end.
 rewrite ArithmeticStandardViews.node_size in EU;cbn [nth] in EU.
 eapply equal_u;[exact EU|].
 eapply (ArithmeticStandardProgressNode.node _ q (up 9 B) (up 9 R) (up 9 m) (up 9 N) (up 9 H) (up 9 S) (up 9 K) (up 9 D) (up 9 Q) (up 9 n) (up 9 t) (up 9 j) (Var 7) (Var 8));[apply under;exact PM| | |].
 - eapply ArithmeticPrefixRules.restrict;[apply under;exact PP|eapply right_equality;[exact EU|apply reflexive]].
 - eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;exact EU|apply under;exact PF].
 - eapply ArithmeticFactTransport.transport;[|apply under;exact PN]. split;[apply eq_reflexivity|split;[apply symmetry;exact EU|exact tt]].
Defined.

End ArithmeticStandardProgressCases.
