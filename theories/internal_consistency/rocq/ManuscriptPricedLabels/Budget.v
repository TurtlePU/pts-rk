(** A label constructor on a physical proof edge consumes at most 64
    Q-levels. The same allowance covers any principal six-rule subject. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticNumeralDeductions ArithmeticMultiplicationLaws ArithmeticProductComparison.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptPricedErasure Require Price.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Definition height h:=Mul(numeral 64)(Succ h).
Lemma times G h:le G h(Mul(numeral 64)h).
Proof. eapply left_equality;[eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]|].
 apply ArithmeticProductComparison.left_monotone;exact(ArithmeticNumeralDeductions.order 64 1 ltac:(lia) G). Qed.
Lemma room G h:le G(Storage.steps 64 h)(height h).
Proof. eapply right_equality;[apply symmetry;eapply transitivity;[apply arithmetic,multiplication_successor|apply Double.append]|].
 apply Physical.steps_mono,times. Qed.
Lemma below G h:le G h(height h).
Proof. eapply transitive;[apply Physical.steps_grow|apply room]. Qed.
Lemma pays G d k (fit:k<=64):le G(Q(Storage.steps k(height d)))(Q(height(Succ d))).
Proof. apply Double.mono;eapply right_equality with(t:=Storage.steps 64(height d)).
 - apply symmetry;eapply transitivity;[apply arithmetic,multiplication_successor|apply Double.append].
 - apply Price.levels,fit.
Qed.
Definition regs(xs:list term)i:=nth i xs Zero.
Definition free (_:nat):=0.
Lemma make G d shape xs (size:forall i,le G(regs xs i)(Q d))(fit:Price.cost free shape<=64):
 le G(Price.value shape(regs xs))(Q(Storage.steps 64 d)).
Proof. apply(Price.weaken G d _ _ _ fit (Price.bound G free shape(regs xs)d size)). Qed.
Lemma post G d shape xs(size:forall i,le G(regs xs i)(Q(height d)))(fit:Price.cost free shape<=64):
 le G(Price.value shape(regs xs))(Q(height(Succ d))).
Proof. eapply transitive;[apply(make G(height d)shape xs size fit)|apply pays;lia]. Qed.
