(** Both physical shifts and all the successive operand erasures use a
    common compact donor. Its width depends only on the two input widths. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticTermTowerBounds
 ArithmeticModelCarrier ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticFormulaActions
 ArithmeticSourceModelWitnesses ArithmeticNaturalTotality.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptErasureScope Require Scope.
From AgreementIntegration Require AgreementRebase.
From ManuscriptErasureLifting Require Donor.
From ManuscriptErasureSubstitute Require Import Frame Geometry RawWrites Donor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation active:=ManuscriptErasureLifting.Donor.active.
Local Abbreviation donor_width:=ManuscriptErasureLifting.Donor.width.
Definition sum z:=Add z z.
Definition predicate:=active(Var 10)(Var 28)(Var 0)(Var 2)(Var 3).
Lemma small:bounded predicate.
Proof. apply bounded_and;[apply fact_bounded|constructor]. Qed.
Lemma current e n k t y:provenance predicate e n k t y=active(e 6)(e 24)n t y.
Proof. unfold provenance,predicate,RoundLogic.call;rewrite ManuscriptErasureLifting.Donor.paired_sub;reflexivity. Qed.

Definition funding (e:nat->term):=And(frame e)(And(model(e 6)(e 25)(Succ(e 6)))
 (And(TypingProgram.model(e 6)(e 25)(Succ(e 6))(e 24))(And(Le(e 1)(e 26))
 (And(Le(e 3)(e 26))(Le(donor_width(sum(e 26)))(e 6)))))).
Lemma funding_ren e f:rename_formula f(funding e)=funding(Frame.mapped(rn f)e).
Proof. unfold funding;cbn[rename_formula];rewrite frame_ren,model_rename,TypingViews.model_ren,ManuscriptErasureLifting.Donor.width_ren;reflexivity. Qed.
Lemma funding_sub e:subst_formula e(funding Var)=funding e.
Proof. unfold funding;cbn[subst_formula];rewrite Frame.frame_sub,ArithmeticHornModelSubstitution.original_model_subst.
 unfold TypingProgram.model;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst.
 unfold donor_width,Workspace.price,ManuscriptErasureLifting.Rebase.ceiling,Storage.exponent;rewrite ArithmeticTermTowerBounds.iterate_subst;
 cbn[subst_term];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in field r].

Theorem install G e n k u y (F:derives G(funding e))(a:derives G(active(e 6)(e 24)n u y)):
 derives G(live predicate e n k u y).
Proof.
 pose(p:=and_left _ _ _ F);pose(c:=and_left _ _ _ a).
 assert(raw:derives G(model(e 6)(e 25)(Succ(e 6))))by(field F).
 assert(six:derives G(TypingProgram.model(e 6)(e 25)(Succ(e 6))(e 24)))by(field F).
 pose(s:=Scope.scope G(e 6)(e 24)(e 6)(e 25)(e 22)(e 23)six raw(get _ _ seed_raw p)
 (get _ _ max_seed p)(get _ _ seed_price p)(digits G e p)n u y c).
 pose(out:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ raw(get _ _ target_raw p)(grow G e 0 6 ltac:(lia)p)
   six(get _ _ target_six p)(grow G e 0 7 ltac:(lia)p)c).
 unfold live;rewrite current;exact(and_intro _ _ _(within _ _ _ _ _ 2 c)(and_intro _ _ _ s(and_intro _ _ _ out a))).
Qed.

Theorem start G e n k u w (F:derives G(funding e))(input:derives G(erases(e 1)(e 2)n u w)):
 derives G(live predicate e n k u w).
Proof.
 pose(p:=and_left _ _ _ F);apply(install _ _ _ _ _ _ F).
 eapply(ManuscriptErasureLifting.Donor.start G(e 1)(e 2)(e 3)(e 4)(sum(e 26)));
 [exact(get _ _ source_raw p)|exact(get _ _ source_six p)|field F|field F|field F| |exact input].
 apply ArithmeticAdditionOrder.monotone;[eapply transitive;[exact(within _ _ _ _ _ 0 input)|field F]|
 eapply transitive;[exact(within _ _ _ _ _ 1 input)|field F]].
Qed.

Theorem advance G e n k u w t a u'
 (F:derives G(funding e))(parent:derives G(erases(e 1)(e 2)(Succ n)t a))
 (old:derives G(live predicate e n k u w))(edge:derives G(shifted(e 3)(e 4)u u')):
 derives G(next predicate e n k w u').
Proof.
 pose(p:=and_left _ _ _ F);pose proof(and_right _ _ _(and_right _ _ _(and_right _ _ _ old)))as c;rewrite current in c.
 assert(V:derives G(Le(e 1)(e 26)))by(field F). assert(W:derives G(Le(e 3)(e 26)))by(field F).
 pose(d:=transitive _ _ _ _(within _ _ _ _ _ 0 parent)V).
 pose(before:=ArithmeticAdditionOrder.monotone _ _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _ d)(transitive _ _ _ _(within _ _ _ _ _ 1 edge)W)).
 pose(after:=ArithmeticAdditionOrder.monotone _ _ _ _ _ d(transitive _ _ _ _(within _ _ _ _ _ 2 edge)W)).
 pose(step:=ManuscriptErasureLifting.Donor.enter G(sum(e 26))(e 6)(e 25)(e 24)(e 3)(e 4)n Zero u w u'
  ltac:(field F)ltac:(field F)ltac:(field F)(get _ _ source_raw p)before after(zero _ _)c edge).
 eapply ex_elim;[exact step|].
 match goal with |-derives (?A::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
 pose(proof:=and_right _ _ _(here J A))end.
 unfold shift_formula;rewrite next_ren;pose proof(m _ F)as f;rewrite funding_ren in f.
 pose(env:=Frame.mapped(rn S)e);pose(fee:=and_left _ _ _ f).
 apply(ManuscriptErasureSubstitute.Donor.put _ _ env _ _ _ _ (Var 0)).
 - eapply(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (grow _ env 0 3 ltac:(lia)fee));
   [field f|exact(get _ _ base_raw fee)|exact(and_left _ _ _ proof)].
 - exact(install _ env _ _ _ _ f(and_right _ _ _ proof)).
Qed.

Theorem provider:ManuscriptErasureSubstitute.Donor.provider predicate(funding Var).
Proof. intros G e n k u w t a x u' F cut parent row old edge;rewrite funding_sub in F;exact(advance _ _ _ _ _ _ _ _ _ F parent old edge). Qed.
Print Assumptions start.
Print Assumptions provider.
