(** Pay one conversion around a selected body leaf.  Only the already
    retyped operand needs the larger, projected-product height. *)
From Stdlib Require Import Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticDiscreteOrder
 ArithmeticCallBounds ArithmeticAdditionOrder ArithmeticMultiplicationOrder.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedBodyConversion Require Cost.
From ManuscriptPricedLabels Require Budget.
From ManuscriptPricedJoin Require Family.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptPricedReturn Require Shell Heights Payment.
From ManuscriptPricedFire Require Bills.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation scale:=Heights.scale.
Local Abbreviation Q:=Double.ceiling.
Definition operator z:=ManuscriptPricedLabels.Budget.height z.
Definition operand z:=ManuscriptPricedLabels.Budget.height(scale 27 z).
Definition child z:=Ledger.height(operand z)(operator z).

Lemma label G i z a (pos:le G(Succ Zero)z)(b:le G a(scale i z)):
 le G(ManuscriptPricedLabels.Budget.height a)(scale (6+S i)z).
Proof.
 apply Heights.times;[vm_compute;lia|].
 exact(Heights.steps G 1 i z a ltac:(pose proof(Nat.pow_nonzero 2 i ltac:(lia));lia) pos b).
Qed.
Lemma child_size G z (pos:le G(Succ Zero)z):le G(child z)(scale 36 z).
Proof.
 pose(d:=label G 27 z (scale 27 z)pos(reflexive _ _)).
 pose(h:=label G 0 z z pos(Heights.start G z)).
 pose(times:=Heights.times G 8 3 7 z _ ltac:(vm_compute;lia) h).
 assert(score:le G(Double.score(operand z)(operator z))(scale 35 z)).
 { apply Heights.add;[exact d|eapply Bills.widen;[|exact times];lia]. }
 apply Heights.add;[exact score|eapply Bills.widen;[|exact times];lia].
Qed.
Lemma side G z (pos:le G(Succ Zero)z):le G(Cost.side z)(scale 25 z).
Proof.
 pose(d:=Heights.times G 256 8 1 z (Succ z) ltac:(vm_compute;lia)
   (Heights.steps G 1 0 z z ltac:(vm_compute;lia)pos(Heights.start G z))).
 pose(dg:=Payment.steps G 5 9 z _ ltac:(lia)ltac:(lia)pos d).
 pose(b:=Payment.steps G 9 10 z _ ltac:(lia)ltac:(lia)pos dg).
 assert(first:le G(Family.first(Cost.digits z))(scale 16 z)).
 { eapply(Payment.level G z 14 10);[exact pos|lia|lia| |exact dg].
   eapply Bills.widen;[|exact b];lia. }
 assert(second:le G(Family.second(Cost.digits z))(scale 22 z)).
 { eapply(Payment.level G z 20 16);[exact pos|lia|lia| |exact first].
   eapply Bills.widen;[|exact b];lia. }
 pose(joined:=Payment.steps G 21 22 z _ ltac:(lia)ltac:(lia)pos second).
 eapply Bills.widen;[|apply Heights.add with(i:=23)];try lia;[|exact joined].
 eapply Bills.widen;[|apply Heights.add with(i:=3)];try lia.
 - eapply Bills.widen;[|apply Heights.start];lia.
 - exact(Heights.times G 8 3 0 z z ltac:(vm_compute;lia)(Heights.start G z)).
Qed.
Theorem selected G z q (pos:le G(Succ Zero)z)(bill:derives G(Cost.bound(child z)z q)):
 le G q(Q(scale 48 z)).
Proof.
 pose(c:=child_size _ _ pos);pose(s:=side _ _ pos).
 assert(fit:forall h,le G h(scale 36 z)->le G(Q(Shell.height h))(Q(scale 48 z))).
 { intros h small;apply Double.mono;eapply Bills.widen;
   [|apply(Payment.steps G 38 36 z h);[lia|lia|exact pos|exact small]];lia. }
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare G(child z)(Cost.side z))| |].
 - eapply transitive;[eapply imp_elim;[apply under;exact(and_left _ _ _ bill)|apply here]|].
   apply under,fit;eapply Bills.widen;[|exact s];lia.
 - eapply transitive;[eapply imp_elim;[apply under;exact(and_right _ _ _ bill)|apply ArithmeticCallBounds.forget_successor,here]|].
   apply under;exact(fit _ c).
Qed.
Print Assumptions selected.
