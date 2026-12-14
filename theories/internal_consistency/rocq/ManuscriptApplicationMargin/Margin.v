(** The original CApplication stores p and q in its last two slots. Each
    earlier slot adds a real squared pair around that suffix. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticNumeralExponent ArithmeticNumeralDeductions ArithmeticExponentLaws.
From ManuscriptPassCertificateCost Require Composition Hit Double.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation one := (Succ Zero).
Definition tail g A T f u p q:=codes[g;A;T;f;u;p;q].
Definition scaled B t:=Mul(Composition.factor B)t.
Definition charge C O l r:=Add(Mul C(Add(Add l r)one))O.
Local Lemma one_left G t:derives G(Eq(Mul one t)t).
Proof. eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]. Qed.
Lemma square G x y:le G(Mul y y)(pair_term x y).
Proof.
 unfold pair_term;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 apply ArithmeticProductComparison.monotone;apply ArithmeticDigitBounds.extend_left.
Qed.
Local Lemma plain G B t:le G t(scaled B t).
Proof.
 eapply left_equality;[apply one_left|]. apply ArithmeticProductComparison.left_monotone.
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 change(le G(numeral 1)(numeral 8));apply ArithmeticNumeralDeductions.order;lia.
Qed.
Local Lemma grow G B x y (h:le G x y):le G(scaled B x)(scaled B y).
Proof. apply ArithmeticMultiplicationOrder.right_monotone,h. Qed.
Lemma scale_pair G B x y C (h:le G C y):le G(Mul C(scaled B y))(scaled B(pair_term x y)).
Proof.
 eapply left_equality with(s:=scaled B(Mul C y)).
 - unfold scaled;eapply transitivity;[apply symmetry,ArithmeticMultiplicationLaws.associative|].
   eapply transitivity;[apply multiplication_left,ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.associative].
 - apply grow;eapply transitive;[apply ArithmeticProductComparison.left_monotone,h|apply square].
Qed.
Local Lemma two G x y:le G(numeral 2)(pair_term x y).
Proof. eapply transitive;[|apply ArithmeticPairDeductions.tag_bound];apply ArithmeticNumeralDeductions.order;lia. Qed.
Local Lemma sum_pair G B x y l r (large:le G(numeral 2)y)(left:le G l(scaled B y))(right:le G r(scaled B y)):
 le G(Add l r)(scaled B(pair_term x y)).
Proof.
 eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact left|exact right]|].
 eapply left_equality with(s:=Mul(numeral 2)(scaled B y)).
 - eapply transitivity;[apply ArithmeticMultiplicationLaws.successor_left|apply addition_left,one_left].
 - exact(scale_pair G B x y _ large).
Qed.
Lemma children G B f u p q:
 le G(Add(Add(Composition.weight B p)(Composition.weight B q))one)(scaled B(codes[f;u;p;q])).
Proof.
 pose(y:=codes[p;q]);pose(z:=codes[u;p;q]).
 assert(left:le G(Composition.weight B p)(scaled B y)) by (apply grow,ArithmeticPairDeductions.left_bound).
 assert(right:le G(Composition.weight B q)(scaled B y)).
 { apply grow;eapply transitive;[exact(ArithmeticPairDeductions.left_bound G q(atom GEmpty))|
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 apply(sum_pair G B f z);[apply two|apply(sum_pair G B u y);[apply two|exact left|exact right]|].
 eapply transitive;[|apply plain]. eapply transitive;[|apply two].
 change(le G(numeral 1)(numeral 2));apply ArithmeticNumeralDeductions.order;lia.
Qed.
Theorem absorb G B a g A T f u p q C O (coef:le G C(tail g A T f u p q))
 (offset:le G O(scaled B(codes[a;g;A;T;f;u;p;q]))):
 le G(charge C O(Composition.weight B p)(Composition.weight B q))(Composition.weight B(Hit.whole a g A T f u p q)).
Proof.
 pose(t:=tail g A T f u p q);pose(fields:=codes[a;g;A;T;f;u;p;q]).
 assert(sum:le G(Add(Add(Composition.weight B p)(Composition.weight B q))one)(scaled B t)).
 { eapply transitive;[apply children|apply grow;exact(Composition.suffix_codes G [g;A;T][f;u;p;q])]. }
 unfold charge;eapply transitive with(t:=scaled B(Hit.whole a g A T f u p q)).
 - apply(sum_pair G B (atom CApplication)fields);[apply two| |exact offset].
   eapply transitive;[apply ArithmeticMultiplicationOrder.right_monotone,sum|exact(scale_pair G B a t C coef)].
 - apply grow,successor_right,reflexive.
Qed.
(** One lower bound per list slot, starting with 16 <= the empty-list tag.
    Use an exponential term so no large unary numeral needs to be written. *)
Fixpoint bits (xs:list term):nat:=match xs with []=>4|_::rest=>bits rest+bits rest end.
Lemma floor G xs:le G(Exp(numeral(bits xs)))(codes xs).
Proof.
 induction xs as [|x xs ih].
 - eapply left_equality;[apply symmetry,ArithmeticNumeralExponent.power|].
   change(le G(numeral 16)(numeral 26));apply ArithmeticNumeralDeductions.order;lia.
 - cbn [bits];eapply left_equality;[apply exponential,ArithmeticNumeralDeductions.add|].
   eapply left_equality;[apply symmetry,ArithmeticExponentLaws.sum|].
   eapply transitive;[apply ArithmeticProductComparison.monotone;exact ih|apply square].
Qed.
Definition limit:=Exp(numeral 512).
Theorem uniform G B a g A T f u p q C O (coef:le G C limit)(offset:le G O limit):
 le G(charge C O(Composition.weight B p)(Composition.weight B q))(Composition.weight B(Hit.whole a g A T f u p q)).
Proof.
 pose(bound:=floor G [g;A;T;f;u;p;q]).
 eapply absorb;[exact(transitive _ _ _ _ coef bound)|].
 eapply transitive;[exact(transitive _ _ _ _ offset bound)|].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|apply plain].
Qed.
Theorem standard G B a g A T f u p q C O (coef:C<=2^512)(offset:O<=2^512):
 le G(charge(numeral C)(numeral O)(Composition.weight B p)(Composition.weight B q))(Composition.weight B(Hit.whole a g A T f u p q)).
Proof.
 apply uniform;unfold limit;eapply right_equality;[apply symmetry,ArithmeticNumeralExponent.power|apply ArithmeticNumeralDeductions.order;assumption|
 apply symmetry,ArithmeticNumeralExponent.power|apply ArithmeticNumeralDeductions.order;assumption].
Qed.
Lemma charge_mono G C O l r l' r' (x:le G l l')(y:le G r r'):le G(charge C O l r)(charge C O l' r').
Proof. apply ArithmeticAdditionOrder.left_monotone,ArithmeticMultiplicationOrder.right_monotone,
 ArithmeticAdditionOrder.left_monotone,ArithmeticAdditionOrder.monotone;assumption. Qed.
Theorem two_slots G B a g A T f u p q C O l r h y (coef:le G C limit)(offset:le G O limit)
 (left:le G l(Composition.weight B p))(right:le G r(Composition.weight B q))
 (height:le G h(charge C O l r))(output:le G y(Double.ceiling h)):
 derives G(Composition.ticket B(Hit.whole a g A T f u p q)y).
Proof.
 eapply transitive;[exact output|apply Double.mono].
 eapply transitive;[exact height|]. eapply transitive;[apply charge_mono;[exact left|exact right]|apply uniform;assumption].
Qed.
Theorem one_slot G B a g A T f u p q use_operator C O l h y (coef:le G C limit)(offset:le G O limit)
 (child:le G l(Composition.weight B(if use_operator:bool then p else q)))
 (height:le G h(charge C O (if use_operator then l else Zero)(if use_operator then Zero else l)))
 (output:le G y(Double.ceiling h)):derives G(Composition.ticket B(Hit.whole a g A T f u p q)y).
Proof.
 destruct use_operator.
 - exact(two_slots G B a g A T f u p q C O l Zero h y coef offset child(zero _ _)height output).
 - exact(two_slots G B a g A T f u p q C O Zero l h y coef offset(zero _ _)child height output).
Qed.
Print Assumptions absorb.
Print Assumptions standard.
Print Assumptions two_slots.
Print Assumptions one_slot.
