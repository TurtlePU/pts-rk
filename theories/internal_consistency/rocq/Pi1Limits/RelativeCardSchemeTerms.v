(** Simultaneous EA term substitution, modulo the literal Hw cardinal
    equivalence. The two tag objects stay fixed under every binder. *)
From Hw Require Import Theories Syntax HSetoidSemantics HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardCore
 RelativeCardOrdinals RelativeCardTerms RelativeCardValues RelativeCardZero RelativeCardCompose RelativeCardPoint
 RelativeCardExtend RelativeCardImage RelativeCardSum RelativeCardProduct RelativeCardIdentity.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation tm := (hs_term_denote M).
Local Abbreviation ext := (hs_extend M).
Variable l r:hs_carrier M.
Fixpoint calc (v:hs_valuation M) t z := match t with
| Var i=>E (v i) z
| Fn0 _=>RelativeCardOrdinals.empty_set B M z
| Fn1 f a=>J(exists x,calc v a x /\ RelativeCardTerms.unary B M f x z)
| Fn2 f a b=>J(exists x y,calc v a x /\ calc v b y /\ RelativeCardTerms.binary B M l r f x y z)
end.
Lemma literal left right v (tl:tm v left=l)(tr:tm v right=r) t z :
 RelativeCardTerms.value B M left right t v z <-> calc v t z.
Proof.
 revert z;induction t;intro z;try reflexivity.
 - rewrite RelativeCardTerms.unary_value;cbn [calc];apply RelativeR.congr;split;intros[x [h law]];exists x;
   split;[apply IHt,h|exact law|apply IHt,h|exact law].
 - rewrite RelativeCardTerms.binary_value,tl,tr;cbn [calc];apply RelativeR.congr;split;intros[x [y [a [b law]]]];
   exists x,y;split;[apply IHt1,a|split;[apply IHt2,b|exact law]|apply IHt1,a|split;[apply IHt2,b|exact law]].
Qed.
Lemma renamed t : forall f v w,(forall i,v(f i)=w i)-> forall z,calc v (ren_term f t) z <-> calc w t z.
Proof.
 induction t;intros f v w env z;cbn[calc ren_term];try reflexivity.
 - now rewrite env.
 - apply RelativeR.congr;split;intros[x [h law]];exists x;split;[apply(IHt f v w env),h|exact law|apply(IHt f v w env),h|exact law].
 - apply RelativeR.congr;split;intros[x [y [a [b law]]]];exists x,y;
  split;[apply(IHt1 f v w env),a|split;[apply(IHt2 f v w env),b|exact law]|apply(IHt1 f v w env),a|split;[apply(IHt2 f v w env),b|exact law]].
Qed.
Variable cl:core l.
Variable cr:core r.
Definition valid (v:hs_valuation M):=forall i,core(v i).
Lemma extended v x (cx:core x)(env:valid v):valid(ext x v).
Proof. intros[|i];[exact cx|apply env]. Qed.
Lemma total v t (env:valid v):J(exists x,core x /\ calc v t x).
Proof.
 pose(w:=ext l(ext r v));pose(f:=fun i=>S(S i)).
 intro no;apply(RelativeCardTerms.total B M hm (Var 0)(Var 1)(ren_term f t)w cl cr
   (extended _ _ cl (extended _ _ cr env)));intros[x [cx row]].
 apply no;exists x;split;[exact cx|apply(proj1(renamed t f w v (fun _=>eq_refl)x)),(proj1(literal (Var 0)(Var 1)w eq_refl eq_refl _ _)),row].
Qed.
Lemma in_core v t z (env:valid v)(row:calc v t z):core z.
Proof.
 pose(w:=ext l(ext r v));pose(f:=fun i=>S(S i)).
 apply(RelativeCardValues.in_core B M hm (Var 0)(Var 1)(ren_term f t)w z cl cr (extended _ _ cl(extended _ _ cr env))).
 apply(proj2(literal (Var 0)(Var 1)w eq_refl eq_refl _ _)),(proj2(renamed t f w v (fun _=>eq_refl)z)),row.
Qed.
Definition agrees (s:nat->term) v w := forall i x,calc v (s i)x -> eqc x (w i).
Variable apart:E l r->B.
Theorem substitution t : forall s v w,valid v -> valid w -> agrees s v w ->
 forall x y,calc v (subst_term s t)x -> calc w t y -> eqc x y.
Proof.
 induction t as[i|k|f a ih|f a ih b jh];intros s v w vv vw aa x y vx wy.
 - apply(RelativeCardCompose.compose B M hm x (w i)y (in_core v (s i)x vv vx)(in_core w (Var i)y vw wy) (aa i x vx)).
   exact(RelativeCardIdentity.from_equality B M hm (w i)y(vw i)wy).
 - apply (proj2(RelativeCardZero.empty_equiv B M x y wy));exact vx.
 - pose proof(in_core v (subst_term s(Fn1 f a)) x vv vx)as cx;pose proof(in_core w (Fn1 f a)y vw wy)as cy.
   apply RelativeHLogic.stable;intro no;apply vx;intros[u [vu ux]];apply wy;intros[z [wz zy]].
   pose proof(in_core v _ u vv vu)as cu;pose proof(in_core w _ z vw wz)as cz.
   apply no;destruct f.
   + exact(RelativeCardExtend.add_point B M hm u z u z x y cu cz cx cy
      (RelativeCardPoint.apart B M hm u)(RelativeCardPoint.apart B M hm z)
      (RelativeCardPoint.literal B M u x ux)(RelativeCardPoint.literal B M z y zy)(ih s v w vv vw aa u z vu wz)).
   + exact(RelativeCardImage.powers B M hm u z x y cu cz cx cy ux zy (ih s v w vv vw aa u z vu wz)).
 - pose proof(in_core v (subst_term s(Fn2 f a b))x vv vx)as cx;pose proof(in_core w (Fn2 f a b)y vw wy)as cy.
   apply RelativeHLogic.stable;intro no;apply vx;intros[u [k [vu [vk op]]]];apply wy;intros[z [j [wz [wj op']]]].
   pose proof(in_core v _ u vv vu)as cu;pose proof(in_core v _ k vv vk)as ck.
   pose proof(in_core w _ z vw wz)as cz;pose proof(in_core w _ j vw wj)as cj.
   pose proof(ih s v w vv vw aa u z vu wz)as uz;pose proof(jh s v w vv vw aa k j vk wj)as kj.
   apply no;destruct f.
   + exact(RelativeCardSum.congruent B M hm l r u k x z j y cl cr cu ck cx cz cj cy apart op op' uz kj).
   + exact(RelativeCardProduct.congruent B M hm u k z j x y cu ck cz cj cx cy op op' uz kj).
Qed.
End Objects.
Print Assumptions substitution.
