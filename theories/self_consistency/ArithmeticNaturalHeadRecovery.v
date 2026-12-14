(** Recover the original Natural fact at its literal head capacity.
    Bounded code fields therefore require only a polynomial target. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNaturalFunctionality ArithmeticNumericConstructors ArithmeticNumericFiniteModel
 ArithmeticNumericRecovery ArithmeticStructuralCallBounds ArithmeticCallCongruence.
Module ArithmeticNaturalHeadRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallCongruence.ArithmeticCallCongruence.
Definition positive_head G a n : derives G (Le (invoke Positive [a;n]) (invoke Natural [a;n])).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|apply reflexive]. Defined.
Definition recover G B R W T a n (MR:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HF:derives G (fact R (Succ B) Natural [a;n]))
 (HC:derives G (Le (invoke Natural [a;n]) W)) : derives G (fact T (Succ W) Natural [a;n]).
Proof.
 eapply or_elim;[exact (ArithmeticNaturalFunctionality.natural_view G B R (Succ B) a n MR HF)| |].
 - eapply two_equal;[apply symmetry;eapply and_left;apply here|apply symmetry;eapply and_right;apply here|].
   apply ArithmeticNumericConstructors.zero;[apply under;exact MT|].
   eapply left_equality;[apply call_two_equal;[eapply and_left|eapply and_right];apply here|apply under;exact HC].
 - apply ArithmeticNumericConstructors.from_positive;[apply under;exact MT| |apply under;exact HC].
   eapply ArithmeticNumericRecovery.positive;[apply under;exact MR|apply under;exact MT|apply here|].
   eapply transitive;[apply positive_head|apply under;exact HC].
Defined.
Definition bounded G B R W T a n D (MR:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HC:derives G (Le (invoke Natural [D;D]) W))
 (HF:derives G (fact R (Succ B) Natural [a;n])) (HA:derives G (Le a D)) :
 derives G (fact T (Succ W) Natural [a;n]).
Proof.
 eapply recover;[exact MR|exact MT|exact HF|].
 eapply transitive;[apply ArithmeticNumericRecovery.head_monotone;[exact HA|]|exact HC].
 eapply transitive;[eapply ArithmeticNumericFiniteModel.natural_value_bound;
 [exact MR|eapply and_left;exact HF|eapply and_right;exact HF]|exact HA].
Defined.
Definition universal : derives []
 (All (All (All (All (All (All (Imp (model (Var 5) (Var 4) (Succ (Var 5)))
 (Imp (model (Var 3) (Var 2) (Succ (Var 3)))
 (Imp (fact (Var 4) (Succ (Var 5)) Natural [Var 1;Var 0])
 (Imp (Le (invoke Natural [Var 1;Var 0]) (Var 3))
 (fact (Var 2) (Succ (Var 3)) Natural [Var 1;Var 0]))))))))))).
Proof. do 6 apply all_intro;do 4 apply imp_intro;eapply recover;
 [do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Defined.
End ArithmeticNaturalHeadRecovery.
Print Assumptions ArithmeticNaturalHeadRecovery.recover.
Print Assumptions ArithmeticNaturalHeadRecovery.bounded.
Print Assumptions ArithmeticNaturalHeadRecovery.universal.
