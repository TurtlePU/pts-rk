(** A finite separation certificate whose table is strictly below its
    capacity. Thus every set digit is in the advertised interval, even
    when an observer is queried at an arbitrary arithmetic term. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticBoundedDigits ArithmeticDigitConstructors ArithmeticDigitUniqueness ArithmeticDigitCertificates ArithmeticDigitBounds
 ArithmeticAdditionOrder ArithmeticExponentLaws ArithmeticMultiplicationOrder ArithmeticFiniteChoiceSyntax
 ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticDomainDeductions
 ArithmeticInductionSyntax ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation member:=ArithmeticFiniteComprehension.member.
Local Abbreviation realizes:=ArithmeticFiniteSets.realizes.
Local Abbreviation insert:=ArithmeticInductionSyntax.insert.
Local Abbreviation sh:=shift_term.
Lemma outside G T n i (B:derives G(Le (Succ T) (cap n))) (N:derives G(Le n i)):derives G(Not(member T i)).
Proof.
 assert (small:derives G(Le (Succ T) (cap i))) by (eapply transitive;[exact B|apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,N]).
 assert (zero_bit:derives G(ArithmeticBoundedDigits.digitF T ArithmeticFiniteComprehension.two i Zero)).
 { eapply (ArithmeticDigitConstructors.bounded_introduce _ _ _ _ _ Zero T Zero).
   - apply symmetry;eapply transitivity;[apply addition_left,arithmetic,multiplication_zero|apply ArithmeticAdditionOrder.left_zero].
   - exact small.
   - apply symmetry;eapply transitivity;[apply arithmetic,addition_zero|apply arithmetic,multiplication_zero].
   - apply ArithmeticDigitBounds.positive. }
 apply imp_intro;eapply imp_elim;[apply arithmetic,successor_nonzero|].
 eapply ArithmeticDigitUniqueness.unique;[apply ArithmeticDigitCertificates.forget_bounds,here|
 apply ArithmeticDigitCertificates.forget_bounds,under,zero_bit].
Qed.
Lemma located G T n i (B:derives G(Le (Succ T) (cap n))) (H:derives G(member T i)):
 derives G(Le (Succ i) n).
Proof.
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G n i)| |apply here].
 apply false_elim;eapply imp_elim;[eapply outside;[apply under;exact B|apply here]|apply under;exact H].
Qed.
Definition exact_set A T n:=And (Le (Succ T) (cap n)) (realizes A T n).
Definition exists_set A n:=BEx (cap n) (exact_set (insert A) (Var 0) (sh n)).
Theorem construct G A n (B:bounded A):derives G(exists_set A n).
Proof.
 unfold exists_set,exact_set.
 eapply ex_elim;[exact (ArithmeticFiniteComprehension.construct G A n B)|].
 rewrite ArithmeticFiniteSets.bits_insert.
 apply ArithmeticDomainDeductions.fresh_exists,and_intro;[eapply and_left;apply here|].
 apply and_intro;[eapply and_left;eapply and_right;apply here|].
 apply ArithmeticFiniteSets.rows_realize;eapply and_right;eapply and_right;apply here.
Qed.
Print Assumptions construct.
Print Assumptions located.
