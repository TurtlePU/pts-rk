(** The ten base axioms at the published translate, for arbitrary terms. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction RelativeCardCompose RelativeCardLanguage RelativeCardPoint RelativeCardExtend RelativeCardSum RelativeCardSplit RelativeCardProduct RelativeCardPower RelativeCardOrder RelativeCardImage RelativeCardBase RelativeCardAtoms.
Import ListNotations.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation ordered := (RelativeCardPairs.opair B M).
Local Abbreviation edge := (RelativeCardIdentity.edge B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation df := (RelativeCardMaps.definable B M).
Local Abbreviation iso := (RelativeCardMaps.iso B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation sym := (RelativeHLogic.sym B M hm).
Local Abbreviation trans := (RelativeDomain.trans B M hm).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation tm := (hs_term_denote M).

Variables l r:term.
Variable w:hs_valuation M.
Local Abbreviation L:=(tm w l). Local Abbreviation U:=(tm w r).
Variable cl:core L. Variable cu:core U. Variable apart:E L U->B.
Variable env:forall i,core(w i).
Local Abbreviation get:=(fun a=>RelativeCardTerms.total B M hm l r a w cl cu env).
Local Abbreviation unary:=(RelativeCardAtoms.unary B M l r w).
Local Abbreviation binary:=(RelativeCardAtoms.binary B M l r w).
Local Abbreviation plus:=(fun a b=>RelativeCardTables.coproduct B M hm L U a b cl cu).
Local Abbreviation prod:=(RelativeCardTables.product B M hm).
Local Abbreviation power:=(RelativeCardCore.powerset B M hm).
Local Abbreviation next:=(RelativeCardTerms.succ_total B M hm).
Local Abbreviation eqtest:=(RelativeCardAtoms.equality B M hm l r).
Local Abbreviation ordertest:=(RelativeCardAtoms.order B M hm l r).
Lemma add_next a b:reads w(hcf_translate l r(Eq(add a(Fn1 0 b))(Fn1 0(add a b)))).
Proof.
 apply RelativeHLogic.stable;intro deny;apply(get a);intros [x [cx ax]];apply(get b);intros [y [cy by_]].
 apply(next y cy);intros [s [cs ys]];apply(plus x y cx cy);intros [p [cp hp]].
 apply(plus x s cx cs);intros [q [cq hq]];apply(next p cp);intros [z [cz pz]].
 apply deny,(proj2(eqtest _ _ w q z (binary 0 _ _ x s q ax (unary 0 b y s by_ ys)hq)
 (unary 0 _ p z(binary 0 a b x y p ax by_ hp)pz))).
 exact(RelativeCardSum.next B M hm L U x y s p q z cu cy cp cq cz apart ys hp hq pz).
Qed.
Lemma mul_next a b:reads w(hcf_translate l r(Eq(mul a(Fn1 0 b))(add(mul a b)a))).
Proof.
 apply RelativeHLogic.stable;intro deny;apply(get a);intros [x [cx ax]];apply(get b);intros [y [cy by_]].
 apply(next y cy);intros [s [cs ys]];apply(prod x y cx cy);intros [p [cp hp]].
 apply(prod x s cx cs);intros [q [cq hq]];apply(plus p x cp cx);intros [z [cz hz]].
 apply deny,(proj2(eqtest _ _ w q z (binary 1 _ _ x s q ax(unary 0 b y s by_ ys)hq)
 (binary 0 _ _ p x z(binary 1 a b x y p ax by_ hp)ax hz))).
 exact(RelativeCardProduct.next B M hm L U x y s p q z cl cu cx cy cp cq cz apart ys hp hq hz).
Qed.
Lemma exp_next a:reads w(hcf_translate l r(Eq(exp2(Fn1 0 a))(add(exp2 a)(exp2 a)))).
Proof.
 apply RelativeHLogic.stable;intro deny;apply(get a);intros [x [cx ax]];apply(next x cx);intros [s [cs xs]].
 apply(power x cx);intros [p [cp hp]];apply(power s cs);intros [q [cq hq]];apply(plus p p cp cp);intros [z [cz hz]].
 pose proof(unary 1 a x p ax hp)as px.
 apply deny,(proj2(eqtest _ _ w q z(unary 1 _ s q(unary 0 a x s ax xs)hq)(binary 0 _ _ p p z px px hz))).
 exact(RelativeCardPower.next B M hm L U x s p q z cl cu cs cp cq cz apart xs hp hq hz).
Qed.
Lemma le_next a b:reads w(hcf_translate l r(Iff(le a(Fn1 0 b))(Or(le a b)(Eq a(Fn1 0 b))))).
Proof.
 apply RelativeHLogic.stable;intro deny;apply(get a);intros [x [cx ax]];apply(get b);intros [y [cy by_]].
 apply(next y cy);intros [s [cs ys]]. pose proof(unary 0 b y s by_ ys)as vs.
 apply deny. change(reads w(Iff(hcf_translate l r(le a(Fn1 0 b)))(Or(hcf_translate l r(le a b))(hcf_translate l r(Eq a(Fn1 0 b)))))).
 rewrite RelativeCardPairs.iff_read,RelativeHLogic.alternative,(ordertest _ _ w x s ax vs).
 transitivity(J(RelativeCardZero.below B M x y \/ eqc x s));[exact(RelativeCardOrder.next B M hm x y s cx cy cs ys)|].
 apply RelativeR.congr. now rewrite(ordertest _ _ w x y ax by_),(eqtest _ _ w x s ax vs).
Qed.
Theorem base i a b p (law:ea_base_formula i a b=Some p):reads w(hcf_translate l r p).
Proof.
 destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];try discriminate;injection law;intros <-.
 - apply RelativeCardZero.successor_nonzero,hm.
 - apply RelativeCardPoint.successor_injective;assumption.
 - apply RelativeCardCompose.add_zero;assumption.
 - apply add_next.
 - apply RelativeCardZero.multiply_zero;assumption.
 - apply mul_next.
 - apply RelativeCardBase.exponent_zero;assumption.
 - apply exp_next.
 - apply RelativeCardZero.order_zero.
 - apply le_next.
Qed.
End Objects.
Print Assumptions base.
