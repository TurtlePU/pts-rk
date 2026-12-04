(** All normal-step clauses agree with an existing weak-head target. Weak/weak uses proved original substitution functionality. Non-application structural sources are rejected, left application uses the smaller-source comparison, and right application uses atomic-function exclusion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakNormalSyntax ArithmeticWeakNormalLeft ArithmeticWeakAtomicFunction ArithmeticWeakFunctionality ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalizedInversion ArithmeticNormalStepProgram ArithmeticNormalStepExclusion ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticWeakNormalCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWeakNormalSyntax.ArithmeticWeakNormalSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.

Definition weak_branch G B C R N V Q n t d u v
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (HW:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])) :
 branch ArithmeticNormalStepProgram.weak_rule G V N (Succ B) Q (Succ V)
 (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;v]) (Eq u v).
Proof.
 pose proof (push 4 V G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 4 V G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 4 V G _ HW) as PW;unfold raise in PW;rewrite ArithmeticNormalizedFacts.fact_rename in PW;cbn [map rename_term] in PW.
 unfold branch;rewrite ArithmeticNormalStepProgram.weak_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?Ctx _=>
 pose proof (argument Ctx ArithmeticNormalStepProgram.weak_rule N (Succ B) Q (Succ V) Context [Var 0;Var 1;Var 3] [n;t;v] 0 eq_refl (here _ _)) as EN;
 pose proof (argument Ctx ArithmeticNormalStepProgram.weak_rule N (Succ B) Q (Succ V) Context [Var 0;Var 1;Var 3] [n;t;v] 1 eq_refl (here _ _)) as ES;
 pose proof (argument Ctx ArithmeticNormalStepProgram.weak_rule N (Succ B) Q (Succ V) Context [Var 0;Var 1;Var 3] [n;t;v] 2 eq_refl (here _ _)) as EU;
 pose proof (external_premise Ctx ArithmeticNormalStepProgram.weak_rule N (Succ B) Q (Succ V) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;v]) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HW2
 end.
 cbn [nth] in EN,ES,EU.
 eapply ArithmeticWeakFunctionality.weak_unique;[apply under;exact PR|apply under;exact PN|apply under;exact PW|].
 eapply ArithmeticFactTransport.transport;[|exact HW2];split;[exact EN|split;[exact ES|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]].
Defined.
Definition node_branch G q side B R m N V Q n t d u v
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q))
 (HP:derives G (before (property B N V Q) t))
 (HW:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])) :
 branch (ArithmeticNormalStepExclusion.node_rule q side) G V N (Succ B) Q (Succ V)
 (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;v]) (Eq u v).
Proof.
 pose proof (push 4 V G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 4 V G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 V G _ HW) as PW;unfold raise in PW;rewrite ArithmeticNormalizedFacts.fact_rename in PW;cbn [map rename_term] in PW.
 unfold branch;rewrite ArithmeticNormalStepExclusion.node_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?Ctx _=>
 pose proof (argument Ctx (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) Q (Succ V) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;t;v] 0 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as EN;
 pose proof (argument Ctx (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) Q (Succ V) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;t;v] 1 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as ES;
 pose proof (argument Ctx (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) Q (Succ V) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;t;v] 2 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as EU;
 pose proof (recursive_premise Ctx (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) Q (Succ V) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;v]) 0 Context
 [ArithmeticNormalStepExclusion.child_context q side;ArithmeticNormalStepExclusion.child side;Var 3] ltac:(destruct side,q;cbn;lia) ltac:(destruct side,q;reflexivity) (here _ _)) as HS
 end.
 rewrite ArithmeticNormalStepExclusion.node_size in EN,ES,EU,HS;cbn [ArithmeticNormalStepExclusion.node_arguments nth] in EN,ES,EU.
 match goal with |-derives ?Ctx _=>assert (WW:derives Ctx (ArithmeticNormalizedFacts.fact (up 4 N) (Succ (up 4 B)) ArithmeticNormalizedProgram.WeakTarget [Var 0;binary (tag q) (Var 1) (Var 2);up 4 d;up 4 u])) by
 (eapply ArithmeticFactTransport.transport;[|apply under;exact PW];split;[apply symmetry;exact EN|split;[apply symmetry;exact ES|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]) end.
 destruct q.
 - apply false_elim;exact (ArithmeticNormalizedInversion.weak_invert _ TPi (up 4 B) (up 4 R) (up 4 m) (up 4 N) (Succ (up 4 B)) (Var 0) _ (up 4 d) (up 4 u) (under _ _ _ PN) WW).
 - apply false_elim;exact (ArithmeticNormalizedInversion.weak_invert _ TLam (up 4 B) (up 4 R) (up 4 m) (up 4 N) (Succ (up 4 B)) (Var 0) _ (up 4 d) (up 4 u) (under _ _ _ PN) WW).
 - destruct side.
   + match goal with |-derives ?Ctx _=>pose proof (recursive_premise Ctx (ArithmeticNormalStepProgram.left_rule AppNode) N (Succ B) Q (Succ V) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;v]) 1 (ArithmeticNormalStepProgram.slot ArithmeticNormalStepProgram.NonLambda) [Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HG end.
     eapply transitivity;[|exact EU]. eapply ArithmeticWeakNormalLeft.compare;[apply under;exact PN|apply under;exact PQ| |exact HG|exact HS|exact WW].
     eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ES|apply first_bound]].
   + match goal with |-derives ?Ctx _=>pose proof (external_premise Ctx (ArithmeticNormalStepProgram.right_rule AppNode) N (Succ B) Q (Succ V) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;v]) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.AtomicNormal) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HG end.
     apply false_elim;eapply ArithmeticWeakAtomicFunction.exclude;[apply under;exact PN|exact HG|exact WW].
Defined.

End ArithmeticWeakNormalCases.
