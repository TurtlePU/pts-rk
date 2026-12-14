(** Open a physical conversion at any retained cutoff. The reached child and
    the two erased cuts all refer to the same hidden full classifier. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptDeletionConversion Require Assemble.
From ManuscriptRetainedChain Require Reached.
From ManuscriptConversionEntry Require View Rows Facts HiddenEntry Wires Credit.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma open_data G p a w Z(s:Reached.site G p(View.head a)w)(kids:View.kids G p a)
 (use:forall J f,moves G J f->forall C z x y,derives J(Rows.data(act f p)(act f a)(act f w)C z x y)->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(HiddenEntry.open_at _ _ _ _ _ s kids);intros J f m C z entry.
 pose(parent:=View.parent_move _ _ _ _ _ _ m s).
 eapply(Wires.from_entry _ _ _ _ _ _ _ (View.packet _ _ _ _ parent(View.kids_move _ _ _ _ _ m kids))entry).
 intros I g mv x y data;rewrite Rows.compose in data;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 exact(use _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv)(rn g C)(rn g z)x y data).
Qed.
Theorem from_rows G p a w Z(s:Reached.site G p(View.head a)w)(kids:View.kids G p a)
 (use:forall J f,moves G J f->forall C z x y h,
  derives J(Rows.data(act f p)(act f a)(act f w)C z x y)->
  derives J(Eq(rn f(w 15))(Succ h))->
  Reached.site J(act f p)(Assemble.child(act f a))(View.state(act f w)C h)->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(open_data G p a w _ s kids);intros J f m C z x y data.
 pose(parent:=View.parent_move _ _ _ _ _ _ m s).
 assert(bound:derives J(Le(View.head(act f a)0)(Double.ceiling(rn f(w 15))))).
 { exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _(Reached.service parent)))))). }
 eapply(Nested.peel J(rn f(w 15))(atom CConversion)(codes(View.fields(act f a)))_ bound).
 intros I g mv h pred _ _.
 pose(mm:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv).
 pose proof(mv _ data)as rows;rewrite Rows.data_ren,Rows.compose in rows.
 change(derives I(Eq(rn g(rn f(w 15)))(Succ h)))in pred;rewrite ArithmeticEquality.rename_term_comp in pred.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ mm (rn g C)(rn g z)(rn g x)(rn g y)h rows pred).
 pose(facts:=Facts.read rows).
 exact(Credit.child _ _ _ _ _ _ (View.parent_move _ _ _ _ _ _ mm s)
  (View.kids_move _ _ _ _ _ mm kids)(Facts.full_left facts)(Facts.small facts)pred).
Qed.
Print Assumptions from_rows.
