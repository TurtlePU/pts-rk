(** A non-application source admits only the identity Head path. This is derived from the literal WeakTarget source constructors, without assuming normality of annotations or bodies. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadPathProgram ArithmeticHeadPathZero ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornActions.
Module ArithmeticHeadPathRigid.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornActions.ArithmeticRelativeHornActions.

Definition no_weak G tag N R m T n t d u (HD:tag<>TApp)
 (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.WeakTarget [n;unary tag t;d;u])) : derives G Bot.
Proof.
 pose proof (ArithmeticNormalizedInversion.weak_invert G tag N R m T (Succ N) n t d u HM HF) as H.
 destruct tag;try exact H;exfalso;apply HD;reflexivity.
Defined.
Definition step_impossible G tag V H N T R m n a j u (HD:tag<>TApp)
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N))) :
 branch ArithmeticHeadPathProgram.step_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n (unary tag a) j u) Bot.
Proof.
 pose proof (push 6 V G _ MT) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 unfold branch.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;unary tag a;j;u] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;unary tag a;j;u] 1 eq_refl (here _ _)) as HT;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n (unary tag a) j u) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 cbn [nth] in HT;unfold up in HT;rewrite unary_rename in HT.
 eapply no_weak;[exact HD|apply under;exact PM|].
 eapply ArithmeticFactTransport.transport;[|exact HW].
 split;[exact HN|split;[exact HT|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition identity G tag V H N T R m n a j u (HD:tag<>TApp)
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n (unary tag a) j u)) :
 derives G (And (Eq j Zero) (Eq (unary tag a) u)).
Proof.
 eapply ArithmeticHeadPathProgram.cases;[|exact MH|exact HF].
 split;[apply ArithmeticHeadPathZero.identity_branch|].
 split;[unfold branch;apply false_elim;exact (step_impossible G tag V H N T R m n a j u HD MT)|exact tt].
Defined.

End ArithmeticHeadPathRigid.
