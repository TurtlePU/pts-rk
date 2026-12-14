(** Split the physical subject substitution and the independent substitution
    on the label tree. Both old label witnesses belong to the same written
    children used by the typing induction. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticCallArguments
 ArithmeticFactTransport ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureSubstitute Require FullNodes RawWrites AnswerViews.
From ManuscriptDeletionWalk Require Import Invariant Rules Services ApplicationData.
From ManuscriptDeletionWalk Require Abstraction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition markings(p a w:env) h l x y:=And(Eq(w 12)(ap x y))(And(CertificateLabels.row(p 18)(p 19)(a 9)h)
 (And(CertificateLabels.row(p 18)(p 19)(a 10)l)(And(cut p w(w 6)h x)(cut p w(w 6)l y)))).
Lemma read_marks G p a w Z (env:derives G(fixed p))(req:derives G(request p(coords elim_app a)w))
 (use:forall J f,moves G J f->forall h l x y,derives J(markings(act f p)(act f a)(act f w)h l x y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(raw:=model_at(raw_banks _ p env)10 ltac:(simpl;tauto)).
 eapply(LabelViews.inspect G(p 18)(p 19)(node CApplication[a 3;a 4;a 5;a 6;a 7;a 8;a 9;a 10])(w 10)Z
  (receiver _ p 2 _ eq_refl env)ltac:(part req)).
 intros k J f v m C H kids;destruct k;rewrite LabelViews.code_ren in C;
 try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact C];discriminate].
 pose(codes:=ArithmeticTreeDeductions.unary_injective _ CApplication _ _ C).
 pose(l:=two_equal _ _ _ _ _ _ _ _ (LabelViews.component _ _ _ 6 codes eq_refl)(eq_reflexivity _ _)(kids 0 _ _ eq_refl)).
 pose(r:=two_equal _ _ _ _ _ _ _ _ (LabelViews.component _ _ _ 7 codes eq_refl)(eq_reflexivity _ _)(kids 1 _ _ eq_refl)).
 assert(mk:derives G(cut p w(w 6)(w 10)(w 12)))by(part req).
 pose proof(m _ mk)as sub;unfold cut,LookupBanks.rows in sub;rewrite fact_rename in sub.
 pose(s:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
  (eq_reflexivity _ _)(symmetry _ _ _ H)(eq_reflexivity _ _)sub).
 pose proof(m _ raw)as src;unfold old in src;rewrite model_rename in src.
 eapply(FullNodes.application J _ _ _ _ (v 8)(v 9)_ _ src s);intros I g x y mg shape dx dy.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose(mm:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg).
 pose proof(mg _ l)as left;pose proof(mg _ r)as right;rewrite fact_rename in left,right;
 cbn[map nth rename_term]in left,right;rewrite !rename_term_comp in left,right.
 repeat rewrite rename_term_comp in shape;repeat rewrite rename_term_comp in dx;repeat rewrite rename_term_comp in dy.
 apply(use I _ mm (rn g(v 8))(rn g(v 9))x y);
 exact(and_intro _ _ _ shape(and_intro _ _ _ left(and_intro _ _ _ right(and_intro _ _ _ dx dy)))).
Qed.
Definition visible p a w t:=And(shape w t)(leaves p a w t).
Lemma visible_ren p a w t f:rename_formula f(visible p a w t)=visible(act f p)(act f a)(act f w)(act f t).
Proof. unfold visible,shape,leaves,cut,LookupBanks.rows,CertificateLabels.row,ap;cbn[rename_formula];rewrite !fact_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Theorem inspect G p a w Z (env:derives G(fixed p))(req:derives G(request p(coords elim_app a)w))
 (use:forall J f,moves G J f->forall t,derives J(visible(act f p)(act f a)(act f w)t)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(raw:=model_at(raw_banks _ p env)10 ltac:(simpl;tauto)).
 eapply(FullNodes.application G(p 12)(p 13)(w 2)(w 5)(a 7)(a 8)(w 11) Z raw ltac:(part req));intros J f x y m sx cx cy.
 pose proof(m _ env)as E;rewrite Abstraction.fixed_ren in E.
 pose proof(m _ req)as R;rewrite request_ren in R;unfold request,sizes,frame,cut,mapped in R;repeat rewrite Abstraction.head_ren in R by(cbn;auto 9).
 eapply(read_marks J(act f p)(act f a)(act f w)_ E R);intros I g mg h l h' l' d;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ sx)as full;cbn[rename_formula]in full;unfold ap in full;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in full.
 pose proof(mg _ cx)as fx;pose proof(mg _ cy)as fy;rewrite AnswerViews.sub_ren in fx,fy;repeat rewrite rename_term_comp in fx,fy.
 pose(t:=fun i=>nth i[rn g x;rn g y;h;l;h';l']Zero).
 apply(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg)t).
 unfold markings,cut,LookupBanks.rows,mapped in d;cbn[bank] in d;repeat rewrite rename_term_comp in d.
 unfold visible,shape,leaves;repeat first[solve[part d]|exact full|exact fx|exact fy|apply and_intro].
Qed.
Print Assumptions inspect.
