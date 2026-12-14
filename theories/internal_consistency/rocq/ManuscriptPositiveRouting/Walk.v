(** Complete pass routing by bounded induction on the original six-rule
    certificate. Conversion reuses the same physical pass. A recursive
    premise retains its own certificate and its actual binder telescope. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveRouting Require Import Settings Recursion Introductions.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassPreservation Require Frozen.
From ManuscriptStableRound Require ZeroCount.
From ManuscriptArithmeticPass Require DegreeProgram Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticFactTransport ArithmeticFormulaActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma frozen G e sh a b h x y c Z(M:derives G(models e))
 (P:derives G(pass e(DegreeProgram.form(Frozen.shape_of sh)a b)h x y c))(pos:derives G(Le(Succ Zero)c)):derives G Z.
Proof.
 pose(f:=Frozen.outputs _ _ _ _ _ _ sh _ _ _ _ _ _ (phy_pass _ _ M)P).
 apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply right_equality;[exact(and_right _ _ _(and_right _ _ _ f))|exact pos].
Qed.
Lemma positive G funding (get:service funding) e q n D E s h T g z x y c
 (A:derives G(subst_formula e funding))(M:derives G(models e))(I:derives G(past(both 11 Recursion.schema)e q))
 (P:derives G(incoming e n D E q s h T g))(S:derives G(pass e s h x y c))(C:derives G(Recursion.cap e s h z(Succ(e 4))))
 (Z:derives G(range e z))(pos:derives G(Le(Succ Zero)c)):derives G(Recursion.cap e x y z(e 4)).
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family (old_typing _ _ M)(and_left _ _ _ P)).
 intros k ok;destruct k;cbn in ok;try solve[exfalso;intuition discriminate].
 all:intros J f a m F cs orig;pose(w:=act f e);pose proof(m _ M)as mm;rewrite models_ren in mm;
 pose proof(m _ S)as moved;rewrite pass_ren in moved;pose proof(F 4)as subj;cbn [head_row typing snd nth]in subj;
 pose(pp:=pass_inputs _ w _ _ _ _ _ _ _ moved(symmetry _ _ _ subj)(eq_reflexivity _ _)).
 1:exact(frozen J w Frozen.sort_head(a 3)Zero _ _ _ _ _ mm pp(m _ pos)).
 1:exact(frozen J w Frozen.variable_head(a 3)Zero _ _ _ _ _ mm pp(m _ pos)).
 1:exact(frozen J w Frozen.product_head(ap(ap(sort(a 3))(sort(a 4)))(a 5))(a 6) _ _ _ _ _ mm pp(m _ pos)).
 all:pose proof(m _ I)as ih;rewrite past_ren in ih;pose proof(m _ Z)as zz;rewrite range_ren in zz;
 pose proof(m _ C)as cap;rewrite Recursion.cap_ren in cap;
 pose(cc:=cap_inputs _ w _ _ _ _ _ _ cap(symmetry _ _ _ subj)(eq_reflexivity _ _));
 pose proof(m _ P)as inp;rewrite incoming_ren in inp;
 pose proof(F 3)as cert;cbn [head_row typing snd nth]in cert;
 pose(lab:=two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ cert)(eq_reflexivity _ _)(and_right _ _ _ inp));
 rewrite Recursion.cap_ren.
 - eapply(lam_case J w (rn f q)a _ _ _ _ _ mm ih);[|exact(cs 0 _ _ eq_refl)|exact lab|exact pp|exact cc|exact zz|exact(m _ pos)].
   eapply right_equality;[exact cert|exact(child_code _ CAbstraction[a 3;a 4;a 5;a 6;a 7;a 8]5 ltac:(cbn;lia))].
 - pose proof(m _ A)as bud;rewrite ArithmeticFormulaActions.rename_subst_formula in bud.
   eapply(app_case J funding get w (rn f q)a _ _ _ _ _ bud mm ih);[| | |exact(cs 0 _ _ eq_refl)|exact(cs 1 _ _ eq_refl)|
     exact orig|exact lab|exact pp|exact cc|exact zz|exact(m _ pos)].
   + eapply right_equality;[exact cert|exact(child_code _ CApplication[a 3;a 4;a 5;a 6;a 7;a 8;a 9;a 10]6 ltac:(cbn;lia))].
   + eapply right_equality;[exact cert|exact(child_code _ CApplication[a 3;a 4;a 5;a 6;a 7;a 8;a 9;a 10]7 ltac:(cbn;lia))].
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [rn f n;rn f D;rn f E;rn f q;rn f s;rn f T;rn f g]);[|exact(and_left _ _ _ inp)].
     repeat split;first[apply symmetry;exact(F 0)|apply symmetry;exact(F 1)|apply symmetry;exact(F 2)|apply symmetry;exact(F 3)|
      apply symmetry;exact(F 4)|apply symmetry;exact(F 5)|apply symmetry;exact(F 6)|exact tt].
 - pose(sub:=LabelViews.conversion _ _ _ _ _ _ _ _ (old_labels _ _ mm)lab).
   eapply(Recursion.child J w (rn f q));[exact mm|exact ih| |exact(and_intro _ _ _(cs 0 _ _ eq_refl) sub)|exact pp|exact cc|exact zz].
   eapply right_equality;[exact cert|exact(child_code _ CConversion[a 3;a 4;a 5;a 6]2 ltac:(cbn;lia))].
Qed.
Lemma step G funding (get:service funding) e q n D E s h T g z x y c
 (A:derives G(subst_formula e funding))(M:derives G(models e))(I:derives G(past(both 11 Recursion.schema)e q))
 (P:derives G(incoming e n D E q s h T g))(S:derives G(pass e s h x y c))(C:derives G(Recursion.cap e s h z(Succ(e 4))))
 (Z:derives G(range e z)):derives G(Recursion.cap e x y z(e 4)).
Proof. eapply or_elim;[exact(ArithmeticDiscreteOrder.discrete G Zero c(zero _ _))| |].
 - eapply ZeroCount.lower;[apply under;exact(and_left _ _ _(Settings.ready _ _ M))|apply under;exact(dest_pass _ _ M)|
   apply under;exact(raw _ _ M)|apply under;exact C|apply under;exact(copied _ _ M _ _ S)|apply symmetry,here].
 - eapply(positive _ funding get e q n D E s h T g z x y c);
 [apply under;exact A|apply under;exact M|apply under;exact I|apply under;exact P|apply under;exact S|apply under;exact C|apply under;exact Z|apply here].
Qed.
Definition shared funding:=And(models Var)funding.
Lemma advance funding(get:service funding) G e q b (M:derives G(subst_formula e(shared funding)))
 (I:derives G(past(both 11 Recursion.schema)e q)):derives G(instance 11 Recursion.schema b e q Var).
Proof. unfold shared in M;cbn [subst_formula]in M;rewrite models_sub in M;rewrite Recursion.matrix;do 4 apply imp_intro;
 eapply(step _ funding get);[do 4 apply under;exact(and_right _ _ _ M)|do 4 apply under;exact(and_left _ _ _ M)|
 do 4 apply under;exact I|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Qed.
Theorem lower G funding (get:service funding) e q n D E s h T g z x y c
 (A:derives G(subst_formula e funding))(M:derives G(models e))(P:derives G(incoming e n D E q s h T g))
 (S:derives G(pass e s h x y c))(C:derives G(Recursion.cap e s h z(Succ(e 4))))(Z:derives G(range e z)):
 derives G(Recursion.cap e x y z(e 4)).
Proof.
 assert(ready:derives G(subst_formula e(shared funding)))by(unfold shared;cbn [subst_formula];rewrite models_sub;exact(and_intro _ _ _ M A)).
 pose proof(BoundedWalk.all 11 Recursion.schema(shared funding) Recursion.small (advance funding get)G e ready)as all.
 pose proof(all_elim _ _ q all)as at_q;rewrite prop_inst in at_q.
 pose proof(BoundedWalk.read G 11 Recursion.schema true e q (fun i=>nth i[n;D;E;s;h;T;g;z;x;y;c]Zero)at_q
 (Recursion.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ M P S C))as H;rewrite Recursion.matrix in H.
 exact(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _ H P) S) C) Z).
Qed.
Print Assumptions positive.
Print Assumptions lower.
