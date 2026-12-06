(** The disjoint union of two definable bijections on disjoint pieces. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction RelativeCardCompose RelativeCardLanguage RelativeCardPoint.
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

Definition disjoint a b := forall x,R x a -> R x b -> B.
Definition union a b c := forall x,R x c <-> J(R x a \/ R x b).
Lemma union_l a b c (u:union a b c):sub a c.
Proof. intros x hx;apply u,RelativeR.unit;now left. Qed.
Lemma union_r a b c (u:union a b c):sub b c.
Proof. intros x hx;apply u,RelativeR.unit;now right. Qed.
Definition restrict a b (P:X->X->Prop) x y:=R x a /\ R y b /\ P x y.
Lemma restrict_def a b P (def:df P):df(restrict a b P).
Proof. apply RelativeCardLanguage.two. unfold restrict;apply RelativeCardLanguage.both;
 [apply(RelativeCardLanguage.at_mem B M (inl 0)(inr a))|apply RelativeCardLanguage.both].
 - apply(RelativeCardLanguage.at_mem B M (inl 1)(inr b)).
 - apply(RelativeCardLanguage.at_relation B M _ def (inl 0)(inl 1)).
Qed.
Definition branches a b a' b' P Q x y:=J(restrict a a' P x y \/ restrict b b' Q x y).
Lemma branches_def a b a' b' P Q (dfp:df P)(dfq:df Q):df(branches a b a' b' P Q).
Proof. apply RelativeCardLanguage.two. unfold branches. apply RelativeCardLanguage.either;
 [apply(RelativeCardLanguage.at_relation B M _ (restrict_def a a' P dfp)(inl 0)(inl 1))|apply(RelativeCardLanguage.at_relation B M _ (restrict_def b b' Q dfq)(inl 0)(inl 1))]. Qed.
Theorem union_map a b c a' b' c' P Q (cc:core c)(cc':core c')
 (u:union a b c)(v:union a' b' c')(sep:disjoint a b)(sep':disjoint a' b')
 (def:df P)(def':df Q)(first:iso a a' P)(second:iso b b' Q):eqc c c'.
Proof.
 destruct first as [ft fb fu fi],second as [gt gb gu gi].
 apply (RelativeCardMaps.realize B M hm c c' _ cc cc' (branches_def a b a' b' P Q def def'));constructor.
 - intros x xc no;apply(proj1(u x)xc);intros [xa|xb].
   + apply(ft x xa);intros [y [ya xy]];apply no;exists y;split;[exact(union_l a' b' c' v y ya)|apply RelativeR.unit;left;unfold restrict;auto].
   + apply(gt x xb);intros [y [yb xy]];apply no;exists y;split;[exact(union_r a' b' c' v y yb)|apply RelativeR.unit;right;unfold restrict;auto].
 - intros y yc no;apply(proj1(v y)yc);intros [ya|yb].
   + apply(fb y ya);intros [x [xa xy]];apply no;exists x;split;[exact(union_l a b c u x xa)|apply RelativeR.unit;left;unfold restrict;auto].
   + apply(gb y yb);intros [x [xb xy]];apply no;exists x;split;[exact(union_r a b c u x xb)|apply RelativeR.unit;right;unfold restrict;auto].
 - intros x y z _ _ _ xy xz no;apply xy;intros [[xa [ya d]]|[xb [yb d]]];apply xz;intros [[xa' [za e]]|[xb' [zb e]]].
   + exact(fu x y z xa ya za d e no).
   + exact(sep x xa xb').
   + exact(sep x xa' xb).
   + exact(gu x y z xb yb zb d e no).
 - intros x y z _ _ _ xz yz no;apply xz;intros [[xa [za d]]|[xb [zb d]]];apply yz;intros [[ya [za' e]]|[yb [zb' e]]].
   + exact(fi x y z xa ya za d e no).
   + exact(sep' z za zb').
   + exact(sep' z za' zb).
   + exact(gi x y z xb yb zb d e no).
Qed.
Definition single u s:=forall x,R x s <-> E x u.
Lemma singleton u (cu:core u):J(exists s,core s /\ single u s).
Proof.
 intro no;apply(RelativeCardPairs.pair_exists B M hm u u cu cu);intros [s [cs p]];apply no;exists s;split;[exact cs|].
 intro x;rewrite(p x);split;[intros h deny;apply h;intros [e|e];exact(e deny)|intro e;apply RelativeR.unit;now left].
Qed.
Lemma single_map u v s t (ss:single u s)(tt:single v t):iso s t (fun _ _=>E u u).
Proof.
 constructor.
 - intros x _;apply RelativeR.unit;exists v;split;[apply tt|];apply refl.
 - intros y _;apply RelativeR.unit;exists u;split;[apply ss|];apply refl.
 - intros x y z _ yt zt _ _. exact(trans y v z (proj1(tt y)yt)(sym z v(proj1(tt z)zt))).
 - intros x y z xs ys _ _ _. exact(trans x u y (proj1(ss x)xs)(sym y u(proj1(ss y)ys))).
Qed.
Lemma point_union a u s t (j:RelativeCardPoint.adjoin B M a u s)(ss:single u t):union a t s.
Proof. intro x;rewrite(j x);apply RelativeR.congr;rewrite (ss x);reflexivity. Qed.
Theorem add_point a b u v s t (cu:core u)(cv:core v)(cs:core s)(ct:core t)
 (fresh:R u a->B)(fresh':R v b->B)(js:RelativeCardPoint.adjoin B M a u s)(jt:RelativeCardPoint.adjoin B M b v t)
 (eq:eqc a b):eqc s t.
Proof.
 apply RelativeHLogic.stable;intro deny;apply(RelativeCardMaps.read B M a b eq);intros [f h].
 apply(singleton u cu);intros [i [ci si]];apply(singleton v cv);intros [j [cj sj]].
 apply deny,(union_map a i s b j t (edge f)(fun _ _=>E u u) cs ct (point_union a u s i js si)(point_union b v t j jt sj)).
 - intros x xa xi. exact(RelativeCardPoint.absent B M hm a u fresh x xa (proj1(si x)xi)).
 - intros x xb xj. exact(RelativeCardPoint.absent B M hm b v fresh' x xb (proj1(sj x)xj)).
 - apply RelativeCardCompose.edge_def.
 - apply RelativeCardLanguage.two,(RelativeCardLanguage.at_eq B M (inr u)(inr u)).
 - exact h.
 - exact(single_map u v i j si sj).
Qed.
End Objects.
Print Assumptions add_point.
