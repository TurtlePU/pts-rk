(** The subsets of a successor partition by membership of the fresh point. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction RelativeCardCompose RelativeCardLanguage RelativeCardPoint RelativeCardExtend RelativeCardSum RelativeCardSplit.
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

Local Abbreviation pow := (RelativeCardCore.power B M).
Local Abbreviation join := (RelativeCardPoint.adjoin B M).
Lemma join_def u:df(fun x y=>join x u y).
Proof.
 apply RelativeCardLanguage.two.
 apply (RelativeCardLanguage.all B M (fun v=>
   (R(v 0)(v 2)->J(R(v 0)(v 1) \/ E(v 0)u)) /\
   (J(R(v 0)(v 1) \/ E(v 0)u)->R(v 0)(v 2)))).
 apply RelativeCardLanguage.both;apply RelativeCardLanguage.implies;
 first [apply(RelativeCardLanguage.at_mem B M(inl 0)(inl 2))|
 apply RelativeCardLanguage.either;[apply(RelativeCardLanguage.at_mem B M(inl 0)(inl 1))|apply(RelativeCardLanguage.at_eq B M(inl 0)(inr u))]].
Qed.
Theorem next l r a s p q c (cl:core l)(cr:core r)(cs:core s)(cp:core p)(cq:core q)(cc:core c)
 (apart:E l r->B)(sn:succ a s)(hp:pow a p)(hq:pow s q)(sum:RelativeCardSum.sum B M l r p p c):eqc q c.
Proof.
 pose proof(RelativeCardPoint.literal B M a s sn)as js.
 pose proof(RelativeCardPoint.old B M a a s js)as inc.
 pose proof(RelativeCardPoint.tip B M hm a a s js)as tip.
 pose proof(RelativeCardPoint.apart B M hm a)as fresh.
 assert(def:RelativeCardSets.definable B M(fun x=>R a x)).
 { exists(mem(Var 1)(Var 0)),(fun _=>a);split;reflexivity. }
 apply RelativeHLogic.stable;intro no;apply(RelativeCardCore.comprehension B M hm q _ cq def);intros [d [cd spec]].
 assert(joined:RelativeCardExtend.union B M p d q).
 { intro x;split.
   - intros xq deny. apply deny;left;apply hp;intros z zx reject.
     apply(proj1(js z)(proj1(hq x)xq z zx));intros [za|eq];[exact(za reject)|].
     apply deny;right;apply spec;split;[exact xq|exact(proj1(RelativeHLogic.mem_congr B M hm z a x x eq(refl x))zx)].
   - intros h deny;apply h;intros [xp|xd];[|exact(proj1(proj1(spec x)xd)deny)].
     apply(proj2(hq x));[intros z zx;apply inc,(proj1(hp x)xp),zx|exact deny]. }
 assert(sep:RelativeCardExtend.disjoint B M p d).
 { intros x xp xd;exact(fresh(proj1(hp x)xp a (proj2(proj1(spec x)xd)))). }
 assert(pd:eqc p d).
 { apply(RelativeCardMaps.realize B M hm p d _ cp cd (join_def a));constructor.
   - intros x xp deny. pose proof(proj1(hp x)xp)as xa.
     apply(RelativeCardSplit.insert B M hm x a s cs (fun z zx=>inc z(xa z zx))tip).
     intros [y [cy [ys jy]]];apply deny;exists y;split;[|exact jy]. apply spec;split;[exact(proj2(hq y)ys)|exact(RelativeCardPoint.tip B M hm x a y jy)].
   - intros y yd deny. destruct(proj1(spec y)yd)as [yq ay].
     apply(RelativeCardSplit.remove B M hm y a (RelativeCardCore.member_core B M hm y q yq cq)).
     intros [x [_ del]];apply deny;exists x;split.
     + apply hp;exact(RelativeCardSplit.inside B M a a s y x js (proj1(hq y)yq)del).
     + exact(RelativeCardSplit.restore B M hm y a x del ay).
   - intros x y z _ _ _;apply RelativeCardSplit.unique,hm.
   - intros x y z xp yp _;apply RelativeCardSplit.cancel;[exact hm|intro ax;exact(fresh(proj1(hp x)xp a ax))|intro ay;exact(fresh(proj1(hp y)yp a ay))]. }
 apply no,(RelativeCardSum.union_sum B M hm l r p d q p p c cl cr cp cp cq cc apart joined sep sum);try assumption.
 - exact(RelativeCardIdentity.reflexive B M hm p cp).
 - exact(RelativeCardCompose.inverse B M hm p d cp cd pd).
Qed.
End Objects.
Print Assumptions next.
