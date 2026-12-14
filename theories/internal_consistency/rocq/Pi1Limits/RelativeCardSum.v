(** The tagged sum has disjoint copies of its original summands. These
    decompositions give sum congruence and the full successor recurrence. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction RelativeCardCompose RelativeCardLanguage RelativeCardPoint RelativeCardExtend.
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

Local Abbreviation choice := (RelativeCardTables.tagged B M).
Local Abbreviation rect := (RelativeCardTables.rectangle B M).
Local Abbreviation join := (RelativeCardPoint.adjoin B M).
Local Abbreviation union := (RelativeCardExtend.union B M).
Local Abbreviation disjoint := (RelativeCardExtend.disjoint B M).
Local Abbreviation member_core := (RelativeCardCore.member_core B M hm).
Definition copy t a p := forall z,R z p <-> J(exists x,R x a /\ ordered x t z).
Definition sum l r a b c := forall z,R z c <-> choice l r a b z.
Lemma copy_exists t a (ct:core t)(ca:core a):J(exists p,core p /\ copy t a p).
Proof.
 intro no;apply(RelativeCardExtend.singleton B M hm t ct);intros [s [cs single]].
 apply(RelativeCardTables.product B M hm a s ca cs);intros [p [cp prod]]. apply no;exists p;split;[exact cp|].
 intro z;rewrite(prod z);split;intros row deny;apply row.
 - intros [x [y [xa [ys op]]]]. apply deny;exists x;split;[exact xa|].
   exact(RelativeCardOrdered.move B M hm x y z x t z (refl x)(proj1(single y)ys)(refl z)op).
 - intros [x [xa op]];apply deny;exists x,t;split;[exact xa|];split;[apply single,refl|exact op].
Qed.
Lemma split_sum l r a b c p q (plus:sum l r a b c)(left:copy l a p)(right:copy r b q)
 (apart:E l r->B):union p q c /\ disjoint p q.
Proof.
 split.
 - intro z;rewrite(plus z). split;intros h no;apply h;intros [hx|hy].
   + apply no;left;apply left,RelativeR.unit,hx.
   + apply no;right;apply right,RelativeR.unit,hy.
   + apply(proj1(left z)hx);intros row;apply no;now left.
   + apply(proj1(right z)hy);intros row;apply no;now right.
 - intros z zp zq. apply(proj1(left z)zp);intros [x [_ xz]]. apply(proj1(right z)zq);intros [y [_ yz]].
   exact(apart(proj2(RelativeCardOrdered.coordinates B M hm x l y r z xz yz))).
Qed.
Theorem combine a b c a' b' c' (cc:core c)(cc':core c')
 (u:union a b c)(v:union a' b' c')(sep:disjoint a b)(sep':disjoint a' b')
 (left:eqc a a')(right:eqc b b'):eqc c c'.
Proof.
 apply RelativeHLogic.stable;intro no. apply(RelativeCardMaps.read B M a a' left);intros [f fm].
 apply(RelativeCardMaps.read B M b b' right);intros [g gm]. apply no.
 exact(RelativeCardExtend.union_map B M hm a b c a' b' c' _ _ cc cc' u v sep sep'
 (RelativeCardCompose.edge_def B M f)(RelativeCardCompose.edge_def B M g)fm gm).
Qed.
Theorem union_sum l r a b c a' b' p (cl:core l)(cr:core r)(ca':core a')(cb':core b')
 (cc:core c)(cp:core p)(apart:E l r->B)(u:union a b c)(sep:disjoint a b)
 (plus:sum l r a' b' p)(aa:eqc a a')(bb:eqc b b')(ca:core a)(cb:core b):eqc c p.
Proof.
 apply RelativeHLogic.stable;intro no;apply(copy_exists l a' cl ca');intros [i [ci left]].
 apply(copy_exists r b' cr cb');intros [j [cj right]].
 destruct(split_sum l r a' b' p i j plus left right apart) as [v sep'].
 apply no,(combine a b c i j p cc cp u v sep sep').
 - apply(RelativeCardCompose.compose B M hm a a' i ca ci aa),(RelativeCardCompose.inverse B M hm i a' ci ca').
   exact(RelativeCardCompose.copy B M hm l a' i cl ca' ci left).
 - apply(RelativeCardCompose.compose B M hm b b' j cb cj bb),(RelativeCardCompose.inverse B M hm j b' cj cb').
   exact(RelativeCardCompose.copy B M hm r b' j cr cb' cj right).
Qed.
Theorem congruent l r a b c a' b' p (cl:core l)(cr:core r)(ca:core a)(cb:core b)(cc:core c)
 (ca':core a')(cb':core b')(cp:core p)(apart:E l r->B)(one:sum l r a b c)(two:sum l r a' b' p)
 (aa:eqc a a')(bb:eqc b b'):eqc c p.
Proof.
 apply RelativeHLogic.stable;intro no;apply(copy_exists l a cl ca);intros [i [ci left]].
 apply(copy_exists r b cr cb);intros [j [cj right]].
 destruct(split_sum l r a b c i j one left right apart)as [u sep].
 apply no,(union_sum l r i j c a' b' p cl cr ca' cb' cc cp apart u sep two);try assumption.
 - exact(RelativeCardCompose.compose B M hm i a a' ci ca' (RelativeCardCompose.copy B M hm l a i cl ca ci left)aa).
 - exact(RelativeCardCompose.compose B M hm j b b' cj cb' (RelativeCardCompose.copy B M hm r b j cr cb cj right)bb).
Qed.
Theorem next l r a b sb p q s (cr:core r)(cb:core b)(cp:core p)(cq:core q)(cs:core s)
 (apart:E l r->B)(bnext:succ b sb)(before:sum l r a b p)(after:sum l r a sb q)(pnext:succ p s):eqc q s.
Proof.
 apply RelativeHLogic.stable;intro no;apply(RelativeCardPairs.ordered_exists B M hm b r cb cr);intros [v [cv pair]].
 assert(joined:join p v q).
 { intro z;split.
   - intros zq deny;apply(proj1(after z)zq);intros [left|[y [ys yz]]].
     + apply deny;left;apply before,RelativeR.unit;now left.
     + apply(proj1(bnext y)ys);intros [yb|yb].
       * apply deny;right. exact(RelativeCardOrdered.unique B M hm b r z v (RelativeCardOrdered.move B M hm y r z b r z yb(refl r)(refl z)yz)pair).
       * apply deny;left;apply before,RelativeR.unit;right;exists y;auto.
   - intros h;apply after;intro deny;apply h;intros [zp|zv].
     + apply(proj1(before z)zp);intros [oldleft|[y [yb yz]]];apply deny;[now left|right;exists y;split;[apply bnext,RelativeR.unit;now right|exact yz]].
     + apply deny;right;exists b;split;[apply bnext,RelativeR.unit;left;apply refl|].
       exact(RelativeCardOrdered.move B M hm b r v b r z(refl b)(refl r)(sym z v zv)pair). }
 assert(fresh:R v p->B).
 { intro vp;apply(proj1(before v)vp);intros [[x [_ xv]]|[y [yb yv]]].
   - exact(apart(proj2(RelativeCardOrdered.coordinates B M hm x l b r v xv pair))).
   - exact(RelativeCardPoint.absent B M hm b b (RelativeCardPoint.apart B M hm b) y yb (proj1(RelativeCardOrdered.coordinates B M hm y r b r v yv pair))). }
 apply no. exact(RelativeCardExtend.add_point B M hm p p v p q s cv cp cq cs fresh (RelativeCardPoint.apart B M hm p) joined
 (RelativeCardPoint.literal B M p s pnext)(RelativeCardIdentity.reflexive B M hm p cp)).
Qed.
End Objects.
Print Assumptions congruent.
Print Assumptions next.
