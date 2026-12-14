(** Transfer the physical children of the six-rule introduction and
    elimination to the two recursive calls at their actual telescopes. *)
From Stdlib Require Import List.
From ManuscriptPositiveRouting Require Import Settings Recursion Principal.
From ManuscriptPositiveRouting Require Lambda Application.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPositiveDescent Require Nodes.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptArithmeticPass Require PassFunction GradeDispatch.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticFormulaActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition type e:=GradeInduction.typed(e 12)(e 13).
Definition label e:=CertificateLabels.row(e 14)(e 15).
Lemma type_ren e n D E q s T g f:rename_formula f(type e n D E q s T g)=type(act f e)(rn f n)(rn f D)(rn f E)(rn f q)(rn f s)(rn f T)(rn f g).
Proof. apply fact_rename. Qed.
Lemma cap_inputs G e s h x y z k (P:derives G(cap e s h z k))(S:derives G(Eq s x))(H:derives G(Eq h y)):derives G(cap e x y z k).
Proof. exact(Nodes.move _ _ _ _ _ _ _ _ _ _ _ S H(eq_reflexivity _ _)(eq_reflexivity _ _)P). Qed.
Lemma pass_inputs G e s h x y c s' h' (P:derives G(pass e s h x y c))(S:derives G(Eq s s'))(H:derives G(Eq h h')):
 derives G(pass e s' h' x y c).
Proof. exact(PassFunction.change_inputs _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)S H P). Qed.
Lemma lam_case G e root a h z x y c (M:derives G(models e))(I:derives G(past(both 11 schema)e root))
 (lt:derives G(Le(Succ(a 8))root))
 (T:derives G(type e(Succ(a 0))(TypingProgram.extend(a 1)(a 5))(TypingProgram.extend(a 2)(a 9))(a 8)(a 6)(a 7)(a 10)))
 (H:derives G(label e(node CAbstraction[a 3;a 4;a 5;a 6;a 7;a 8])h))
 (P:derives G(pass e(lam(a 5)(a 6))h x y c))(C:derives G(cap e(lam(a 5)(a 6))h z(Succ(e 4))))
 (Z:derives G(range e z))(pos:derives G(Le(Succ Zero)c)):derives G(cap e x y z(e 4)).
Proof.
 eapply(LabelViews.lambda _ _ _ _ _ _ _ _ _ _ _ (old_labels _ _ M) H);intros J f m child mark eqh.
 pose(w:=act f e);pose(t:=act f a);pose proof(m _ P)as pp;rewrite pass_ren in pp;unfold lam in pp;rewrite ArithmeticBinaryConstructors.binary_rename in pp.
 pose proof(m _ C)as cc;rewrite Recursion.cap_ren in cc;unfold lam in cc;rewrite ArithmeticBinaryConstructors.binary_rename in cc.
 pose proof(m _ I)as ih;rewrite past_ren in ih;pose proof(m _ M)as mm;rewrite models_ren in mm.
 pose proof(m _ Z)as zz;rewrite range_ren in zz;pose proof(m _ T)as ty;rewrite type_ren in ty.
 rewrite Recursion.cap_ren;eapply(Lambda.route _ w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mm ih(m _ lt)).
 - exact(and_intro _ _ _ ty mark).
 - eapply pass_inputs;[exact pp|apply eq_reflexivity|apply symmetry;exact eqh].
 - eapply cap_inputs;[exact cc|apply eq_reflexivity|apply symmetry;exact eqh].
 - exact zz.
 - exact(m _ pos).
Qed.
Lemma app_case G funding(get:service funding)e root a h z x y c (A:derives G(subst_formula e funding))
 (M:derives G(models e))(I:derives G(past(both 11 schema)e root))(f_lt:derives G(Le(Succ(a 9))root))(u_lt:derives G(Le(Succ(a 10))root))
 (T:derives G(type e(a 0)(a 1)(a 2)(app_cert a)(ap(a 7)(a 8))(a 14)(a 12)))
 (F:derives G(type e(a 0)(a 1)(a 2)(a 9)(a 7)(product a)(a 13)))
 (U:derives G(type e(a 0)(a 1)(a 2)(a 10)(a 8)(a 5)(a 11)))
 (old:TypingViews.premises G(e 11)(Succ(e 10))(TypingProgram.original elim_app a))
 (H:derives G(label e(app_cert a)h))
 (P:derives G(pass e(ap(a 7)(a 8))h x y c))(C:derives G(cap e(ap(a 7)(a 8))h z(Succ(e 4))))
 (Z:derives G(range e z))(pos:derives G(Le(Succ Zero)c)):derives G(cap e x y z(e 4)).
Proof.
 eapply(Principal.marks _ _ _ _ _ _ (old_labels _ _ M) H);intros J f m l v hl hv eqh.
 pose(w:=act f e);pose(t:=act f a);pose proof(m _ P)as pp;rewrite pass_ren in pp;unfold ap in pp;rewrite ArithmeticBinaryConstructors.binary_rename in pp.
 pose proof(m _ C)as cc;rewrite Recursion.cap_ren in cc;unfold ap in cc;rewrite ArithmeticBinaryConstructors.binary_rename in cc.
 pose proof(m _ M)as mm;rewrite models_ren in mm;pose proof(m _ I)as ih;rewrite past_ren in ih.
 pose proof(m _ Z)as zz;rewrite range_ren in zz.
 pose proof(m _ T)as ty;rewrite type_ren,cert_ren in ty;unfold ap in ty;rewrite ArithmeticBinaryConstructors.binary_rename in ty.
 pose proof(m _ F)as fn;rewrite type_ren,product_ren in fn;pose proof(m _ U)as arg;rewrite type_ren in arg.
 pose proof(m _ A)as bud;rewrite ArithmeticFormulaActions.rename_subst_formula in bud.
 pose proof(m _ H)as mk;unfold label,CertificateLabels.row in mk;rewrite fact_rename in mk;cbn [map]in mk;rewrite cert_ren in mk.
 rewrite Recursion.cap_ren;eapply(Application.route _ funding get w (rn f root)t l v _ _ _ _ bud mm ih(m _ f_lt)(m _ u_lt)).
 - apply and_intro;[exact ty|eapply two_equal;[apply eq_reflexivity|apply symmetry;exact eqh|exact mk]].
 - exact(and_intro _ _ _ fn hl).
 - exact(and_intro _ _ _ arg hv).
 - exact(Principal.orig_ren _ _ _ _ _ m old).
 - eapply pass_inputs;[exact pp|apply eq_reflexivity|apply symmetry;exact eqh].
 - eapply cap_inputs;[exact cc|apply eq_reflexivity|apply symmetry;exact eqh].
 - exact zz.
 - exact(m _ pos).
Qed.
