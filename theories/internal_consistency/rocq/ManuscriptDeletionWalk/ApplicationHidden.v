(** Execute deletion on the operator's original product classifier, including
    under its binder. Pay for the hidden value, then read the exact two cuts
    and raised operand back from the single original Substitute row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticProjectedRawInput ArithmeticDevelopedRawValueBound ArithmeticModelCarrier
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCallArguments ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews FullNodes.
From ManuscriptDeletionWalk Require Import Invariant Rules Services ApplicationData ApplicationPremises.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term. Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition selected(p a w:env):=BEx(p 20)(RawWrites.sub(sh(p 12))(sh(p 13))(sh(w 2))(sh(w 5))(sh(old_type a))(Var 0)).
Lemma selected_ren p a w f:rename_formula f(selected p a w)=selected(act f p)(act f a)(act f w).
Proof. unfold selected,BEx;cbn[rename_formula];rewrite AnswerViews.sub_ren,!ArithmeticFormulaActions.rename_shift;
 unfold old_type;rewrite classifier_ren;reflexivity. Qed.
Lemma put G p a w y (val:derives G(Le y(p 20)))(sub:derives G(cut p w(w 5)(old_type a)y)):derives G(selected p a w).
Proof. apply(ex_intro _ _ y);unfold inst,RawWrites.sub,RawWrites.original;cbn[subst_formula];rewrite fact_subst;
 cbn[map subst_term replace_zero];rewrite !instantiate_shift_term;exact(and_intro _ _ _ val sub). Qed.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem choose G p a w (env:derives G(fixed p))(req:derives G(request p(coords elim_app a)w))
 (sc:derives G(all_scopes p a w))(fee:derives G(price p a w)):derives G(selected p a w).
Proof.
 pose(M:=model_at(raw_banks _ p env)10 ltac:(simpl;tauto)).
 pose(F:=ApplicationPremises.fields G a w).
 assert(cutoff:derives G(Le(w 2)(w 1)))by(part req).
 assert(d:derives G(Eq(a 0)(Succ(w 1))))by(part req).
 pose(n:=shorter _ _ _ d);pose(s:=operand_size _ _ _ F);pose(t:=product _ _ _ F).
 assert(us:ArithmeticProjectedRawInput.scoped G(w 1)(w 5)).
 { exists(p 12),(p 13);split;[exact M|part sc]. }
 assert(ps:ArithmeticProjectedRawInput.scoped G(Succ(w 1))(old_type a)).
 { exists(p 12),(p 13);split;[exact M|exact(and_left _ _ _ sc)]. }
 pose(B:=base a w);pose(lim:=transitive _ _ _ _(ArithmeticTermTowerBounds.monotone 153 _ _ _ (inclusion _ _ _ _ fee))
 (and_left _ _ _(and_right _ _ _ fee))).
 pose(N:=ArithmeticTermTowerBounds.increasing 2 G B).
 eapply(ArithmeticProjectedRawInput.observe G B (w 1)(w 2)(w 5)(old_type a)_ us ps cutoff n s t);intros J f y m v.
 rewrite selected_ren;destruct v as [R raw actual scoped_new crude].
 pose proof(m _ M)as dst;unfold old in dst;rewrite model_rename in dst.
 pose proof(m _ lim)as lr;cbn[rename_formula]in lr;rewrite ArithmeticTermTowerBounds.iterate_rename in lr.
 pose(row:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ lr raw dst actual).
 pose proof(m _ N)as N0;cbn[rename_formula]in N0;rewrite ArithmeticTermTowerBounds.iterate_rename in N0.
 pose(credit:=ArithmeticDevelopedRawValueBound.at_value J _ R (rn f B)(rn f(w 1))(rn f(w 2))(rn f(w 5))(rn f(old_type a))y
 raw actual(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m us)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m ps)
 (m _ cutoff)(transitive _ _ _ _(m _ n)N0)(transitive _ _ _ _(m _ s)N0)(transitive _ _ _ _(m _ t)N0)).
 pose proof(m _ (and_left _ _ _ fee))as cap;cbn[rename_formula]in cap;rewrite !ArithmeticTermTowerBounds.iterate_rename in cap.
 unfold old_type in row;rewrite classifier_ren in row.
 exact(put J(act f p)(act f a)(act f w)y(transitive _ _ _ _ credit cap)row).
Qed.
Definition produced(p a w t:env):=And(invisible p a w t)(Le(classifier a(t 6)(t 7))(p 20)).
Lemma separate G p a w y Z (raw:derives G(model(p 12)(p 13)(Succ(p 12))))
 (small:derives G(Le y(p 20)))(row:derives G(cut p w(w 5)(old_type a)y))
 (use:forall J f,moves G J f->forall t,derives J(produced(act f p)(act f a)(act f w)t)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(FullNodes.product G(p 12)(p 13)(w 2)(w 5)(a 3)(a 4)(a 5)(a 6)y Z raw row);intros J f X Y u m eq lift da db.
 pose(t:=fun i=>nth i[Zero;Zero;Zero;Zero;Zero;Zero;X;Y;u]Zero).
 pose proof(m _ row)as sub;unfold cut,LookupBanks.rows in sub;rewrite fact_rename in sub;cbn[map rename_term]in sub;unfold old_type in sub;rewrite classifier_ren in sub.
 pose(root:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)eq sub).
 apply(use _ _ m t);exact(and_intro _ _ _(and_intro _ _ _ root(and_intro _ _ _ da(and_intro _ _ _ lift db)))(left_equality _ _ _ _ eq(m _ small))).
Qed.
Theorem inspect G p a w Z (raw:derives G(model(p 12)(p 13)(Succ(p 12))))(found:derives G(selected p a w))
 (use:forall J f,moves G J f->forall t,derives J(produced(act f p)(act f a)(act f w)t)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact found|].
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(h:=here J A)end.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(and_right _ _ _ h)as cut0.
 unfold sh,old_type in cut0;rewrite classifier_ren in cut0.
 eapply(separate _ (act S p)(act S a)(act S w)(Var 0)_ src(and_left _ _ _ h)cut0).
 intros J f mg t F;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold produced,invisible,cut,LookupBanks.rows,bank,classifier,mapped in F;cbn[rename_term]in F.
 repeat rewrite rename_term_comp in F.
 apply(use J _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg)t);exact F.
Qed.
Print Assumptions choose.
Print Assumptions inspect.
