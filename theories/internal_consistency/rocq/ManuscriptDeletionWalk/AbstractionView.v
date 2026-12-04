(** Split both independent original substitutions and the classifier. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureSubstitute Require AnswerViews RawWrites ProductPayload.
From ManuscriptPassDeletedRules Require LambdaWires.
From ManuscriptDeletionWalk Require Import Invariant Rules Services Abstraction Binder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)).
Local Ltac section_of a:=first[exact a|exact(and_left _ _ _ a)|let r:=constr:(and_right _ _ _ a)in section_of r].
Definition shifts(p a w t:RoundLogic.env):=let b:=bank p in
 And(LookupBanks.rows b 10 Shift[Zero;w 5;t 5])
 (And(LookupBanks.rows b 10 Shift[Zero;w 6;t 6])(LookupBanks.rows b 10 Substitute[w 2;w 5;a 5;t 0])).
Definition full(p a w t:RoundLogic.env):=And(Eq(w 11)(lam(t 0)(t 1)))(And(Eq(w 13)(prod(a 3)(a 4)(t 0)(t 2)))
 (And(RawWrites.shifted(p 12)(p 13)(w 5)(t 5))(And(cut p w(w 5)(a 5)(t 0))
 (And(RawWrites.sub(p 12)(p 13)(Succ(w 2))(t 5)(a 6)(t 1))
 (RawWrites.sub(p 12)(p 13)(Succ(w 2))(t 5)(a 7)(t 2)))))).
Lemma full_ren p a w t f:rename_formula f(full p a w t)=full(act f p)(act f a)(act f w)(act f t).
Proof. unfold full,cut,LookupBanks.rows;cbn[rename_formula];rewrite LambdaWires.lam_ren,ProductPayload.prod_ren,
 LambdaWires.shift_ren,fact_rename,!AnswerViews.sub_ren;reflexivity. Qed.
Definition label(p a w t:RoundLogic.env):=And(Eq(w 12)(lam(SubjectTags.grades(a 3)(a 4))(t 4)))
 (And(CertificateLabels.row(p 18)(p 19)(a 8)(t 3))(And(RawWrites.shifted(p 12)(p 13)(w 6)(t 6))
 (RawWrites.sub(p 12)(p 13)(Succ(w 2))(t 6)(t 3)(t 4)))).
Lemma read_labels G p a w Z (env:derives G(fixed p))(req:derives G(request p(coords intro_lam a)w))
 (use:forall J f,moves G J f->forall t,derives J(label(act f p)(act f a)(act f w)t)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(raw:=model_at(raw_banks _ p env)10 ltac:(simpl;tauto)).
 eapply(LabelViews.lambda G(p 18)(p 19)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)(w 10)Z(receiver _ p 2 _ eq_refl env)ltac:(section_of req)).
 intros J f m h leaf shape.
 assert(cm:derives G(cut p w(w 6)(w 10)(w 12)))by(section_of req).
 pose proof(m _ cm)as cut0;unfold cut,LookupBanks.rows in cut0;rewrite fact_rename in cut0.
 pose proof(m _ raw)as original;unfold old in original;rewrite model_rename in original.
 assert(cut':derives J(RawWrites.sub(rn f(p 12))(rn f(p 13))(rn f(w 2))(rn f(w 6))
   (lam(SubjectTags.grades(rn f(a 3))(rn f(a 4)))h)(rn f(w 12)))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [rn f(w 2);rn f(w 6);rn f(w 10);rn f(w 12)]);[|exact cut0].
   exact(eq_reflexivity _ _,(eq_reflexivity _ _,(symmetry _ _ _ shape,(eq_reflexivity _ _,tt)))). }
 eapply(LambdaWires.labels J _ _ _ _ _ _ _ _ _ original cut');intros I g h' l mg eq shift subt.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose(mm:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg).
 pose(t:=fun i=>nth i[Zero;Zero;Zero;rn g h;h';Zero;l]Zero).
 apply(use I _ mm t).
 pose proof(mg _ leaf)as r;unfold CertificateLabels.row in r;rewrite fact_rename in r;cbn[map]in r.
 cbn[rename_term]in r;repeat rewrite rename_term_comp in r;repeat rewrite rename_term_comp in eq;repeat rewrite rename_term_comp in shift;repeat rewrite rename_term_comp in subt.
 exact(and_intro _ _ _ eq(and_intro _ _ _ r(and_intro _ _ _ shift subt))).
Qed.
Theorem inspect G p a w Z (env:derives G(fixed p))(req:derives G(request p(coords intro_lam a)w))
 (use:forall J f,moves G J f->forall t,
 derives J(shapes(act f a)(act f w)t)->derives J(wires(act f p)(act f a)(act f w)t)->
 derives J(shifts(act f p)(act f a)(act f w)t)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(raw:=model_at(raw_banks _ p env)10 ltac:(simpl;tauto)).
 eapply(LambdaWires.full G(p 12)(p 13)(w 2)(w 5)(a 3)(a 4)(a 5)(a 6)(a 7)(w 11)(w 13)Z raw
   ltac:(section_of req)ltac:(section_of req)).
 intros J f X s Y l m eqs eqt shift decl body family.
 pose(v:=fun i=>nth i[X;s;Y;Zero;Zero;l]Zero).
 assert(first:derives J(full(act f p)(act f a)(act f w)v)).
 { exact(and_intro _ _ _ eqs(and_intro _ _ _ eqt(and_intro _ _ _ shift(and_intro _ _ _ decl(and_intro _ _ _ body family))))). }
 pose proof(m _ env)as E;rewrite fixed_ren in E.
 pose proof(m _ req)as R;rewrite request_ren in R;unfold request,sizes,frame,cut,mapped in R;repeat rewrite head_ren in R by(cbn;auto 8).
 eapply(read_labels J(act f p)(act f a)(act f w)_ E R);intros I g mg u lab.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ first)as ff;rewrite full_ren in ff.
 pose(t:=fun i=>nth i[rn g X;rn g s;rn g Y;u 3;u 4;rn g l;u 6]Zero).
 pose(mm:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg).
 unfold full,cut,LookupBanks.rows,mapped in ff;unfold label,mapped in lab;cbn[bank] in ff;repeat rewrite rename_term_comp in ff;repeat rewrite rename_term_comp in lab.
 apply(use I _ mm t).
 - unfold shapes;repeat first[solve[section_of ff]|solve[section_of lab]|apply and_intro].
 - unfold wires;repeat first[solve[section_of ff]|solve[section_of lab]|apply and_intro].
 - unfold shifts;apply and_intro;[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ ff)))|apply and_intro].
   + exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ lab))).
   + exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ff)))).
Qed.
Print Assumptions inspect.
