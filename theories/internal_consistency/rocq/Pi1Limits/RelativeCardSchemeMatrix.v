(** Hw's subset-bounded H formula and the quantifier over all cardinal
    representatives agree. The image of each bounded representative is
    supplied by its actual cardinal-order witness. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Theories Syntax HSetoidSemantics HCardinalBoundedFormulas HCardinalEAModel.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardCore RelativeCardSets
 RelativeCardTerms RelativeCardValues RelativeCardZero RelativeCardCompose RelativeCardImage RelativeCardIdentity
 RelativeCardSchemeTerms RelativeCardSchemeTruth RelativeCardScheme.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation leq := (RelativeCardZero.below B M).
Local Abbreviation inc := (RelativeCardSets.included B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation tm := (hs_term_denote M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Variable l r:hs_carrier M.
Variable cl:core l.
Variable cr:core r.
Variable apart:E l r->B.
Local Abbreviation calc := (RelativeCardSchemeTerms.calc B M l r).
Local Abbreviation holds := (RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Local Abbreviation lifted := (RelativeCardSchemeTerms.extended B M).
Local Abbreviation total := (RelativeCardSchemeTerms.total B M hm l r cl cr).
Local Abbreviation inside := (RelativeCardSchemeTerms.in_core B M hm l r cl cr).
Local Abbreviation stable := (RelativeCardSchemeTruth.stable B M l r).
Local Abbreviation literal := (RelativeCardSchemeTerms.literal B M l r).
Lemma drop t (h:occurs_term 0 t=false) : ren_term S (ren_term Nat.pred t)=t.
Proof. induction t;cbn [ren_term occurs_term] in *;try reflexivity.
 - destruct n;[discriminate|reflexivity].
 - now rewrite IHt.
 - apply orb_false_iff in h as[a b];now rewrite (IHt1 a),(IHt2 b).
Qed.
Lemma unique t v x y (vx:calc v t x)(vy:calc v t y):E x y.
Proof.
 pose(w:=ext l(ext r v));pose(f:=fun i=>S(S i)).
 apply(RelativeCardValues.unique B M hm (Var 0)(Var 1)(ren_term f t) w x y);
  apply(proj2(literal (Var 0)(Var 1)w eq_refl eq_refl _ _)),(proj2(RelativeCardSchemeTerms.renamed B M l r t f w v (fun _=>eq_refl)_));assumption.
Qed.
Lemma guard t v x b (fresh:occurs_term 0 t=false)(vv:valid v)(cx:core x)(row:calc v (ren_term Nat.pred t)b):
 holds(ext x v)(le(Var 0)t) <-> leq x b.
Proof.
 assert(can:calc(ext x v)t b).
 { rewrite <-(drop t fresh) at 1. apply(proj2(RelativeCardSchemeTerms.renamed B M l r _ S(ext x v)v(fun _=>eq_refl)b)),row. }
 pose proof(inside v _ b vv row)as cb.
 split;intros some no.
 - apply some;intros[i [j [xi [tj test]]]].
   pose proof(inside (ext x v)(Var 0)i(lifted v x cx vv)xi)as ci.
   pose proof(inside (ext x v)t j(lifted v x cx vv)tj)as cj.
   exact(RelativeCardImage.order B M hm i j x b ci cx cj cb
    (RelativeCardIdentity.from_equality B M hm i x ci (RelativeHLogic.sym B M hm x i xi))
    (RelativeCardIdentity.from_equality B M hm j b cj (unique t (ext x v)j b tj can))test no).
 - apply no;exists x,b;split;[apply RelativeHLogic.refl,hm|split;assumption].
Qed.
Lemma quantifier left right v t q :
 reads v (hcf_translate left right (All(Imp(le(Var 0)t)q))) <->
 J(exists b,RelativeCardTerms.value B M left right (ren_term Nat.pred t)v b /\
  forall x,inc x b -> reads(ext x v)(hcf_translate(ren_term S left)(ren_term S right)q)).
Proof.
 pose (p:=hcf_translate(ren_term S left)(ren_term S right)q).
 assert(skip:forall x b,reads(ext x(ext b v))(ren(up_ren S)p) <-> reads(ext x v)p).
 { intros x b;rewrite RelativeCardSets.renamed;apply RelativeRecovery.interpret_ext;intros[|i];reflexivity. }
 cbn[hcf_translate le];rewrite RelativeHLogic.existential. apply RelativeR.congr;split;intros[b h];exists b.
 - apply RelativeHLogic.conjunction in h as[vb all];split;[exact vb|]. intros x xb;exact(proj1(skip x b)(all x xb)).
 - apply RelativeHLogic.conjunction. destruct h as[vb all];split;[exact vb|]. intros x xb;exact(proj2(skip x b)(all x xb)).
Qed.
Lemma at_equivalent p v x y (vv:valid v)(cx:core x)(cy:core y)(xy:eqc x y):
 holds(ext x v)p <-> holds(ext y v)p.
Proof.
 rewrite <-(subst_id p) at 1. apply(RelativeCardSchemeTruth.substitution B M hm l r cl cr apart);
  [apply lifted;assumption|apply lifted;assumption|].
 apply(RelativeCardSchemeTruth.variables B M hm l r cl cr (fun i=>i));try (apply lifted;assumption).
 intros[|i];[exact xy|apply RelativeCardIdentity.reflexive;[exact hm|apply vv]].
Qed.
Theorem bounded_matrix p (bound:bounded p):formula_wf TEA p=true -> forall left right v,
 valid v->tm v left=l->tm v right=r-> (reads v(hcf_translate left right p)<->holds v p).
Proof.
 induction bound as[a b|f a|f a b|f a b c|p hp ih|p q hp ih hq jh|t q fresh hq ih];
  intros wf left right v vv L R.
 - cbn[hcf_translate holds];rewrite RelativeCardZero.expression.
   apply RelativeR.congr;split;intros[x [y [vx [vy test]]]];exists x,y;split.
   + exact(proj1(literal left right v L R a x)vx).
   + split;[exact(proj1(literal left right v L R b y)vy)|apply RelativeCardZero.equiv_read in test;exact test].
   + exact(proj2(literal left right v L R a x)vx).
   + split;[exact(proj2(literal left right v L R b y)vy)|apply RelativeCardZero.equiv_read;exact test].
 - discriminate.
 - destruct f;[|discriminate]. cbn[hcf_translate holds];rewrite RelativeCardZero.expression.
   apply RelativeR.congr;split;intros[x [y [vx [vy test]]]];exists x,y;split.
   + apply(literal left right v L R),vx.
   + split;[apply(literal left right v L R),vy|apply RelativeCardZero.order_read in test;exact test].
   + apply(literal left right v L R),vx.
   + split;[apply(literal left right v L R),vy|apply RelativeCardZero.order_read;exact test].
 - discriminate.
 - cbn[hcf_translate holds RelativeRecovery.interpret];now rewrite (ih wf left right v vv L R).
 - apply andb_true_iff in wf as[wp wq]. cbn[hcf_translate holds RelativeRecovery.interpret];
    now rewrite (ih wp left right v vv L R),(jh wq left right v vv L R).
 - apply andb_true_iff in wf as[_ wq]. rewrite quantifier.
   assert(child:forall x,core x -> reads(ext x v)(hcf_translate(ren_term S left)(ren_term S right)q)<->holds(ext x v)q).
   { intros x cx;apply ih;try rewrite hs_term_denote_ren;try assumption;apply lifted;assumption. }
   split.
   + intros some x cx lexb;apply(stable q (ext x v));intro no;apply some;intros[b [val all]].
     pose proof(proj1(literal left right v L R _ b)val)as can.
     pose proof(inside v _ b vv can)as cb.
     apply(proj1(guard t v x b fresh vv cx can)lexb);intros[y [yb xy]].
     pose proof(RelativeCardCore.subset_core B M hm y b yb cb)as cy.
     apply no,(proj2(at_equivalent q v x y vv cx cy xy)),(proj1(child y cy)),all,yb.
   + intros all no;apply(total v (ren_term Nat.pred t)vv);intros[b [cb can]]. apply no;exists b.
     split;[exact(proj2(literal left right v L R _ b)can)|]. intros x xb.
     pose proof(RelativeCardCore.subset_core B M hm x b xb cb)as cx.
     apply(proj2(child x cx)),(all x cx),(proj2(guard t v x b fresh vv cx can)),RelativeR.unit.
     exists x;split;[exact xb|apply RelativeCardIdentity.reflexive;assumption].
Qed.
End Objects.
Print Assumptions bounded_matrix.
