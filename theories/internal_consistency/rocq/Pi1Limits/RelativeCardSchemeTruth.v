(** All arithmetic quantifiers range over the actual rank core. Atomic
    equality and order use cardinal witnesses inside the same answer. *)
From Hw Require Import Theories Syntax HSetoidSemantics.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardCore
 RelativeCardZero RelativeCardCompose RelativeCardImage RelativeCardIdentity RelativeCardSchemeTerms.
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
Local Abbreviation ext := (hs_extend M).
Variable l r:hs_carrier M.
Local Abbreviation calc := (RelativeCardSchemeTerms.calc B M l r).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Local Abbreviation agrees := (RelativeCardSchemeTerms.agrees B M l r).
Definition relation (ord:bool) := if ord then leq else eqc.
Definition atom ord v a b := J(exists x y,calc v a x /\ calc v b y /\ relation ord x y).
Fixpoint holds v p := match p with
| Eq a b=>atom false v a b
| Rel2 0 a b=>atom true v a b
| Imp p q=>holds v p -> holds v q
| Not q=>holds v q->B
| All q=>forall x,core x->holds(ext x v)q
| _=>B
end.
Lemma stable p : forall v,J(holds v p)->holds v p.
Proof.
 induction p as[| |f| |p ih q jh|p ih|p ih];intros v h;cbn [holds] in *.
 - intro no;apply h;intro yes;exact(yes no).
 - exact(h(fun b=>b)).
 - destruct f;[intro no;apply h;intro yes;exact(yes no)|exact(h(fun b=>b))].
 - exact(h(fun b=>b)).
 - intro px;apply jh;intro no;apply h;intro f;exact(no(f px)).
 - intro px;apply h;intro f;exact(f px).
 - intros x cx;apply ih;intro no;apply h;intro f;exact(no(f x cx)).
Qed.
Variable cl:core l.
Variable cr:core r.
Variable apart:E l r->B.
Local Abbreviation total := (RelativeCardSchemeTerms.total B M hm l r cl cr).
Local Abbreviation inside := (RelativeCardSchemeTerms.in_core B M hm l r cl cr).
Local Abbreviation term_sub := (RelativeCardSchemeTerms.substitution B M hm l r cl cr apart).
Local Abbreviation inverse := (RelativeCardCompose.inverse B M hm).
Local Abbreviation compose := (RelativeCardCompose.compose B M hm).
Lemma move_test ord x y a b (cx:core x)(cy:core y)(ca:core a)(cb:core b)(xa:eqc x a)(yb:eqc y b):
 relation ord x y -> relation ord a b.
Proof.
 destruct ord;[exact(RelativeCardImage.order B M hm x y a b cx ca cy cb xa yb)|].
 intro xy;exact(compose a y b ca cb (compose a x y ca cy (inverse x a cx ca xa)xy)yb).
Qed.
Lemma atoms_sub ord s v w a b (vv:valid v)(vw:valid w)(agreement:agrees s v w):
 atom ord v (subst_term s a)(subst_term s b) <-> atom ord w a b.
Proof.
 split;intros some no;apply some;intros[x [y [vx [vy test]]]].
 - apply(total w a vw);intros[i [ci wi]]. apply(total w b vw);intros[j [cj wj]].
   apply no;exists i,j;split;[exact wi|split;[exact wj|]].
   exact(move_test ord x y i j (inside v _ x vv vx)(inside v _ y vv vy)ci cj
    (term_sub a s v w vv vw agreement x i vx wi)(term_sub b s v w vv vw agreement y j vy wj)test).
 - apply(total v (subst_term s a)vv);intros[i [ci vi]]. apply(total v (subst_term s b)vv);intros[j [cj vj]].
   apply no;exists i,j;split;[exact vi|split;[exact vj|]].
   pose proof(inside w a x vw vx)as cx;pose proof(inside w b y vw vy)as cy.
   exact(move_test ord x y i j cx cy ci cj
     (inverse i x ci cx (term_sub a s v w vv vw agreement i x vi vx))
     (inverse j y cj cy (term_sub b s v w vv vw agreement j y vj vy))test).
Qed.
Lemma lift_agrees s v w x (cx:core x)(agreement:agrees s v w):agrees(up_subst s)(ext x v)(ext x w).
Proof.
 intros[|i] z row.
 - exact(RelativeCardCompose.inverse B M hm x z cx
   (RelativeCardCore.subset_core B M hm z x (fun t hz=>proj2(RelativeHLogic.mem_congr B M hm t t x z (RelativeHLogic.refl B M hm t)row)hz)cx)
   (RelativeCardIdentity.from_equality B M hm x z cx row)).
 - apply(agreement i z). apply(proj1(RelativeCardSchemeTerms.renamed B M l r (s i) S (ext x v)v(fun _=>eq_refl)z)),row.
Qed.
Theorem substitution p : forall s v w,valid v -> valid w -> agrees s v w ->
 (holds v (subst s p) <-> holds w p).
Proof.
 induction p as[a b|f a|f a b|f a b c|p ih q jh|p ih|p ih];intros s v w vv vw agreement;cbn [subst holds];try reflexivity.
 - apply atoms_sub;assumption.
 - destruct f;[apply atoms_sub;assumption|reflexivity].
 - now rewrite (ih s v w vv vw agreement),(jh s v w vv vw agreement).
 - now rewrite (ih s v w vv vw agreement).
 - split;intros h x cx;apply(ih (up_subst s)(ext x v)(ext x w)
    (RelativeCardSchemeTerms.extended B M v x cx vv)(RelativeCardSchemeTerms.extended B M w x cx vw)
    (lift_agrees s v w x cx agreement)),h,cx.
Qed.
Lemma variables f v w (vv:valid v)(vw:valid w)(eqs:forall i,eqc(v(f i))(w i)):
 agrees(fun i=>Var(f i))v w.
Proof.
 intros i x row. pose proof(inside v (Var(f i)) x vv row)as cx.
 exact(compose x (v(f i))(w i) cx (vw i)
  (inverse (v(f i))x (vv(f i))cx (RelativeCardIdentity.from_equality B M hm _ x (vv(f i))row))(eqs i)).
Qed.
Lemma renaming p f v w (vv:valid v)(vw:valid w)(eqs:forall i,eqc(v(f i))(w i)):
 holds v (ren f p)<->holds w p.
Proof. rewrite ren_as_subst. apply substitution;[exact vv|exact vw|apply variables;assumption]. Qed.
End Objects.
Print Assumptions substitution.
