(** Arithmetic at named ordinals up to and including a maximal one.
    Intermediate ordinals for multiplication and exponentiation are
    obtained from the supplied output name. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax HSetoidSemantics.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardOrdinals
 RelativeSumMargin ZeroMarginLaws ZeroMarginNames.
Unset Implicit Arguments.
Section Arithmetic.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Variable s:ZeroMarginLaws.certificate.
Local Abbreviation J:=(RelativeR.J B).
Local Abbreviation E:=(RelativeHLogic.eqv B M).
Local Abbreviation num:=(RelativeSumMargin.numeral B M).
Local Abbreviation next:=(RelativeCardOrdinals.successor B M).
Local Abbreviation digit:=(RelativeSumMargin.digit B M).
Local Abbreviation A:=(RelativeSumMargin.addition B M).
Local Abbreviation P:=(ZeroMarginLaws.product B M).
Local Abbreviation T:=(ZeroMarginLaws.power B M).
Lemma prefix j i x (le:i<=j)(nx:num j x):J(exists a,num i a).
Proof.
 replace j with(i+(j-i)) in nx by lia;intro deny.
 apply(RelativeSumMargin.prefix B M i(j-i)x nx);intros[a [na _]];apply deny;now exists a.
Qed.
Lemma choose (S L R:Prop)(exists_S:J S)(stable_L:J L->L)(stable_R:J R->R)
 (at_S:S->(L<->R)):L<->R.
Proof. unfold RelativeR.J in *;firstorder. Qed.
Lemma add i j a b c (ha:num i a)(hb:num j b): A a b c <-> num(i+j)c.
Proof.
 revert b c hb;induction j as [|j ih];intros b c hb.
 - rewrite Nat.add_0_r,(ZeroMarginLaws.add_zero B M hm s a b c (RelativeSumMargin.numeral_natural B M hm i a ha) hb).
   split;[intro eq;exact(ZeroMarginNames.proper B M hm i a c (RelativeHLogic.sym B M hm c a eq)ha)|
    intro nc;exact(RelativeSumMargin.unique B M hm i c a nc ha)].
 - rewrite Nat.add_succ_r. apply(choose _ _ _ (proj1(digit j b)hb));try apply RelativeHLogic.stable.
   intros[d [nd db]]. rewrite(ZeroMarginLaws.add_succ B M hm s a d b c db),digit.
   apply RelativeR.congr;apply FirstOrderModel.ex_ext;intro y;rewrite(ih d y nd);reflexivity.
Qed.
Lemma mul i j a b c (ha:num i a)(hb:num j b):P a b c <-> num(i*j)c.
Proof.
 revert b c hb;induction j as[|j ih];intros b c hb.
 - rewrite Nat.mul_0_r;apply(ZeroMarginLaws.mul_zero B M hm s a b c (RelativeSumMargin.numeral_natural B M hm i a ha) hb).
 - apply(choose _ _ _ (proj1(digit j b)hb));try apply RelativeHLogic.stable.
   intros[d [nd db]]. rewrite(ZeroMarginLaws.mul_succ B M hm s a d b c db),Nat.mul_succ_r.
   split.
   + intros more;apply RelativeHLogic.stable;intro deny;apply more;intros[y [p ay]].
     apply deny;apply(proj1(add (i*j)i y a c (proj1(ih d y nd)p)ha));exact ay.
   + intros nc deny;apply(prefix (i*j+i)(i*j)c ltac:(lia) nc);intros[y ny].
     apply deny;exists y;split;[apply(ih d y nd);exact ny|apply(add (i*j)i y a c ny ha);exact nc].
Qed.
Lemma exp j b c (hb:num j b):T b c <-> num(2^j)c.
Proof.
 revert b c hb;induction j as[|j ih];intros b c hb.
 - apply(ZeroMarginLaws.exp_zero B M hm s b c hb).
 - apply(choose _ _ _ (proj1(digit j b)hb));try apply RelativeHLogic.stable.
   intros[d [nd db]]. rewrite(ZeroMarginLaws.exp_succ B M hm s d b c db).
   replace(2^S j)with(2^j+2^j)by(rewrite Nat.pow_succ_r';lia).
   split.
   + intros more;apply RelativeHLogic.stable;intro deny;apply more;intros[y [power sum]].
     pose proof(proj1(ih d y nd)power)as ny;apply deny;exact(proj1(add _ _ y y c ny ny)sum).
   + intros nc deny;apply(prefix(2^j+2^j)(2^j)c ltac:(lia) nc);intros[y ny];apply deny.
     exists y;split;[apply(ih d y nd);exact ny|exact(proj2(add _ _ y y c ny ny)nc)].
Qed.
Lemma value i j x (nx:num j x): num i x <-> J(i=j).
Proof.
 split.
 - intros ni no;destruct(Nat.eq_dec i j)as[eq|ne];[exact(no eq)|].
   exact(ZeroMarginNames.conflict B M hm i j x x ne ni nx(RelativeHLogic.refl B M hm x)).
 - intros h;apply RelativeHLogic.stable;intro deny;apply h;intros ->;exact(deny nx).
Qed.
End Arithmetic.
Print Assumptions add.
Print Assumptions mul.
Print Assumptions exp.
