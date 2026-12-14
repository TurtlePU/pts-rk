(** An application with an existing atomic-normal function has no weak-head target. Literal beta is excluded by atomic/lambda constructor discrimination; the function clause is excluded by the existing normal-versus-weak theorem. The argument need not be normal. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalInversion ArithmeticNormalWeakExclusion ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticWeakAtomicFunction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition beta_branch G B R m N n a b d u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (HA:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.AtomicNormal [n;a])) :
 branch ArithmeticNormalizedProgram.target_beta G B R m N (Succ B)
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;binary TApp a b;d;u]) Bot.
Proof.
 pose proof (push 7 B G _ MN) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 7 B G _ HA) as PA;unfold raise in PA;rewrite ArithmeticNormalizedFacts.fact_rename in PA;cbn [map rename_term] in PA.
 unfold branch.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticNormalizedProgram.target_beta R m N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;binary TApp a b;d;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticNormalizedProgram.target_beta R m N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;binary TApp a b;d;u] 1 eq_refl (here _ _)) as ES
 end.
 cbn [nth] in EN,ES;unfold up in ES;rewrite binary_rename in ES.
 eapply ArithmeticNormalInversion.atomic_no_lambda;[apply under;exact PM|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact PA]. split;[apply symmetry;exact EN|split;[apply symmetry;eapply binary_first;exact ES|exact tt]].
Defined.
Definition function_branch G B R m N n a b d u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (HA:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.AtomicNormal [n;a])) :
 branch ArithmeticNormalizedProgram.target_function G B R m N (Succ B)
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;binary TApp a b;d;u]) Bot.
Proof.
 pose proof (push 5 B G _ MN) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 5 B G _ HA) as PA;unfold raise in PA;rewrite ArithmeticNormalizedFacts.fact_rename in PA;cbn [map rename_term] in PA.
 unfold branch.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticNormalizedProgram.target_function R m N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;binary TApp a b;d;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticNormalizedProgram.target_function R m N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;binary TApp a b;d;u] 1 eq_refl (here _ _)) as ES;
 pose proof (recursive_premise C ArithmeticNormalizedProgram.target_function R m N (Succ B) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;binary TApp a b;d;u]) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 cbn [nth] in EN,ES;unfold up in ES;rewrite binary_rename in ES.
 eapply (ArithmeticNormalWeakExclusion.normal_no_weak _ false);[apply under;exact PM| |exact HW].
 eapply ArithmeticFactTransport.transport;[|apply under;exact PA]. split;[apply symmetry;exact EN|split;[apply symmetry;eapply binary_first;exact ES|exact tt]].
Defined.
Definition exclude G B R m N n a b d u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (HA:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.AtomicNormal [n;a]))
 (HW:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;binary TApp a b;d;u])) : derives G Bot.
Proof. eapply ArithmeticNormalizedFacts.cases;[|exact MN|exact HW];split;[exact (beta_branch G B R m N n a b d u MN HA)|split;[exact (function_branch G B R m N n a b d u MN HA)|exact tt]]. Defined.

End ArithmeticWeakAtomicFunction.
