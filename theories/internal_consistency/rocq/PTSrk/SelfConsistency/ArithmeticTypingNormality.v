(** Normality of every auxiliary typing output is an actual EA deduction.
    The five typing clauses use proved lookup/readback laws; source coverage
    and subject preservation are separate obligations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticScopeCarrier
  ArithmeticNormalCallBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingNormalCarrier ArithmeticTypingNormalSteps.
Module ArithmeticTypingNormality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticScopeCarrier.ArithmeticScopeCarrier ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticTypingNormalCarrier.ArithmeticTypingNormalCarrier ArithmeticTypingNormalSteps.ArithmeticTypingNormalSteps.
Definition type_normal G V B W Z R S T U n D t A
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HF:derives G (fact T (Succ V) Typing [n;D;t;A])) : derives G (fact U (Succ Z) Normal [n;A]).
Proof.
  pose proof (scope_head G V B W T n D t A HC HF) as HB.
  pose proof (normal_head G V B Z T n D t A HZ HF) as HN.
  eapply cases;[|exact HT|exact HF].
  split;[exact (leaf_step G false V B W Z R S T U n D t A HC HZ HR HS HT HU HB HN)|].
  split;[exact (leaf_step G true V B W Z R S T U n D t A HC HZ HR HS HT HU HB HN)|].
  split;[exact (node_step G PiNode V B W Z R S T U n D t A HC HZ HR HS HT HU HB HN)|].
  split;[exact (node_step G LamNode V B W Z R S T U n D t A HC HZ HR HS HT HU HB HN)|].
  split;[exact (node_step G AppNode V B W Z R S T U n D t A HC HZ HR HS HT HU HB HN)|exact tt].
Defined.
End ArithmeticTypingNormality.
Print Assumptions ArithmeticTypingNormality.type_normal.
