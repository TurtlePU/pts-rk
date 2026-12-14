(** Evaluate either original atomic comparison at any two actual term rows. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction RelativeCardCompose RelativeCardLanguage RelativeCardPoint RelativeCardExtend RelativeCardSum RelativeCardSplit RelativeCardProduct RelativeCardPower RelativeCardOrder RelativeCardImage RelativeCardBase.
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

Local Abbreviation val := (RelativeCardTerms.value B M).
Local Abbreviation below := (RelativeCardZero.below B M).
Lemma eq_move a b c d (ac:E a c)(bd:E b d):eqc a b -> eqc c d.
Proof.
 unfold RelativeCardZero.equivalent.
 exact(proj1(RelativeDomain.proper B M hm hcs_equinumerous_template (fun n=>match n with 0=>a|_=>b end) (fun n=>match n with 0=>c|_=>d end) ltac:(intros [|i];[exact ac|exact bd]))).
Qed.
Lemma le_move a b c d (ac:E a c)(bd:E b d):below a b -> below c d.
Proof.
 intros old no;apply old;intros [x [xb ax]];apply no;exists x;split.
 - intros z zx;exact(proj1(RelativeHLogic.mem_congr B M hm z z b d(refl z)bd)(xb z zx)).
 - exact(eq_move a x c x ac(refl x)ax).
Qed.
Lemma equality l r a b w x y (ax:val l r a w x)(by_:val l r b w y):
 reads w(hcf_translate l r(Eq a b)) <-> eqc x y.
Proof.
 change (reads w(hcf_pair_formula l r a b (hcs_equinumerous_formula (Var 1)(Var 0))) <-> eqc x y).
 rewrite RelativeCardZero.expression. split.
 - intros old;apply RelativeHLogic.stable;intro deny;apply old;intros [i [j [ai [bj cmp]]]].
   apply RelativeCardZero.equiv_read in cmp.
   apply deny,(eq_move i j x y (RelativeCardValues.unique B M hm l r a w i x ai ax)(RelativeCardValues.unique B M hm l r b w j y bj by_)),cmp.
 - intro cmp;apply RelativeR.unit;exists x,y;split;[exact ax|];split;[exact by_|apply RelativeCardZero.equiv_read,cmp].
Qed.
Lemma order l r a b w x y (ax:val l r a w x)(by_:val l r b w y):
 reads w(hcf_translate l r(le a b)) <-> below x y.
Proof.
 change(reads w(hcf_pair_formula l r a b (HOrdinalGraphs.h_instance HSetoidCardinalOperations.hcs_order_template [Var 1;Var 0])) <-> below x y).
 rewrite RelativeCardZero.expression. split.
 - intros old no;apply old;intros [i [j [ai [bj cmp]]]]. apply RelativeCardZero.order_read in cmp.
   exact(le_move i j x y (RelativeCardValues.unique B M hm l r a w i x ai ax)(RelativeCardValues.unique B M hm l r b w j y bj by_)cmp no).
 - intro cmp;apply RelativeR.unit;exists x,y;split;[exact ax|];split;[exact by_|apply RelativeCardZero.order_read,cmp].
Qed.
Lemma unary l r w f a x y (ax:val l r a w x)(step:RelativeCardTerms.unary B M f x y):val l r (Fn1 f a) w y.
Proof. apply RelativeCardTerms.unary_value,RelativeR.unit;exists x;auto. Qed.
Lemma binary l r w f a b x y z (ax:val l r a w x)(by_:val l r b w y)
 (step:RelativeCardTerms.binary B M(tm w l)(tm w r)f x y z):val l r (Fn2 f a b) w z.
Proof. apply RelativeCardTerms.binary_value,RelativeR.unit;exists x,y;auto. Qed.
End Objects.
Print Assumptions equality.
Print Assumptions order.
