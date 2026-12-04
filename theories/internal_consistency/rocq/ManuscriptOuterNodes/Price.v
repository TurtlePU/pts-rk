(** The old abstraction's last slot pays for the signed body lift. All
    structural tickets use the entering digit as their common base. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticExponentLaws
 ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticNumeralDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptPassCertificateCost Require Double Composition Renewal Physical.
From ManuscriptApplicationMargin Require Margin.
From ManuscriptPricedReturn Require Heights.
From ManuscriptPricedLift Require Profile.
From ManuscriptPricedJoin Require Family.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Definition slots(a:env):=[a 3;a 4;a 5;a 6;a 7;a 8].
Definition old(a:env):=node CAbstraction(slots a).
Definition new(a:env)t q:=node CAbstraction[a 3;a 4;a 5;t;a 7;q].
Lemma base_weight G B c:le G B(Composition.weight B c).
Proof. eapply transitive with(t:=Composition.factor B);[eapply transitive;[apply successor_right,reflexive|apply ArithmeticDigitBounds.extend_left]|].
 eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|].
 apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone,zero. Qed.
Lemma member G tag xs i c (hit:nth_error xs i=Some c):le G c(node tag xs).
Proof. eapply transitive;[exact(Physical.field_le G xs i c hit)|].
 eapply transitive;[apply Physical.mass_le|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Qed.
Theorem abstraction G B a t q (key:le G(old a)B)(body:le G t(Q B))(child:derives G(Composition.ticket B(a 8)q)):
 derives G(Composition.ticket B(old a)(new a t q)).
Proof.
 apply Renewal.rebuild;[cbn;lia|].
 assert(field:forall j c,nth_error(slots a)j=Some c->derives G(Composition.ticket B(Physical.mass(slots a))c)).
 { intros j c occ;eapply transitive;[exact(member G CAbstraction _ _ _ occ)|eapply transitive;[exact key|apply Composition.raw]]. }
 intros [|[|[|[|[|[|i]]]]]] y hit;cbn in hit;try(destruct i;discriminate);injection hit as <-.
 - exact(field 0 _ eq_refl).
 - exact(field 1 _ eq_refl).
 - exact(field 2 _ eq_refl).
 - eapply transitive;[exact body|apply Double.mono,base_weight].
 - exact(field 4 _ eq_refl).
 - exact(Renewal.field G B(slots a)5 _ _ eq_refl child).
Qed.
Definition side:=Family.side Zero.
Theorem lifted G B a:le G(Profile.limit side(Composition.weight B(a 8)))(Q(Composition.weight B(old a))).
Proof.
 pose(h:=Composition.weight B(a 8)).
 assert(one:le G(Succ Zero)h).
 { unfold h,Composition.weight;eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|].
   eapply ArithmeticProductComparison.monotone;[eapply transitive;[|apply Renewal.eight];exact(ArithmeticNumeralDeductions.order 8 1 ltac:(lia) G)|].
   apply ArithmeticSuccessorDeductions.successor_monotone,zero. }
 assert(pay:le G(Heights.scale 6 h)(Composition.weight B(old a))).
 { eapply transitive with(t:=Heights.scale 6(Margin.scaled B(codes(slots a)))).
   - apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone.
     eapply transitive;[exact(ArithmeticPairDeductions.left_bound G(a 8)(atom GEmpty))|].
     exact(Composition.suffix_codes G [a 3;a 4;a 5;a 6;a 7][a 8]).
   - eapply transitive;[apply Margin.scale_pair|apply ArithmeticMultiplicationOrder.right_monotone,successor_right,reflexive].
     eapply transitive;[|apply(Margin.floor G(slots a))].
     apply ArithmeticExponentLaws.monotone,ArithmeticNumeralDeductions.order;cbn;lia. }
 apply Double.mono;eapply transitive;[|exact pay].
 apply Heights.steps;[cbn;lia|exact one|].
 apply Heights.add.
 - exact(Heights.constant G 9 4 h ltac:(cbn;lia)one).
 - exact(Heights.times G 16 4 0 h h ltac:(cbn;lia)(Heights.start G h)).
Qed.
Print Assumptions abstraction.
Print Assumptions lifted.
