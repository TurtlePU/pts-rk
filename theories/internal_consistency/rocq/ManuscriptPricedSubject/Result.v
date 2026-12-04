(** The old erased application is explicit. The new erasure and signed key
    are selected in the same model, with the key's own numerical bound. *)
From ManuscriptPricedLift Require Endpoint.
From ManuscriptCompactGuards Require Guards.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptSourceSix Require Import SignedRows.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Definition result V H n s l t b:=And(erases V H n s l)
 (BEx V(And(erases(sh V)(sh H)(sh n)(sh t)(Var 0))
 (Endpoint.answer(sh V)(sh H)(sh n)(sh b)(sh l)(Var 0)))).
Lemma result_ren V H n s l t b f:rename_formula f(result V H n s l t b)=
 result(rn f V)(rn f H)(rn f n)(rn f s)(rn f l)(rn f t)(rn f b).
Proof. unfold result,BEx;cbn [rename_formula];rewrite !erases_ren,Endpoint.answer_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G V H n s l t b y (first:derives G(erases V H n s l))(last:derives G(erases V H n t y))
 (edge:derives G(Endpoint.answer V H n b l y)):derives G(result V H n s l t b).
Proof.
 apply and_intro;[exact first|apply(ex_intro _ _ y)].
 unfold inst,erases;cbn [subst_formula subst_term replace_zero];rewrite fact_subst.
 unfold Endpoint.answer,BEx,SignedRows.row;cbn [subst_formula];rewrite fact_subst;
 cbn [map subst_term replace_zero];rewrite !ArithmeticDigitSubstitution.lift_shift,!instantiate_shift_term.
 apply and_intro;[exact(Workspace.field _ _ _ _ _ 2 last)|apply and_intro;assumption].
Qed.
Lemma read G V H n s l t b Z (data:derives G(result V H n s l t b))
 (use:forall J f,TypingViews.moves G J f->forall y,
 derives J(erases(rn f V)(rn f H)(rn f n)(rn f s)(rn f l))->
 derives J(erases(rn f V)(rn f H)(rn f n)(rn f t)y)->
 derives J(Endpoint.answer(rn f V)(rn f H)(rn f n)(rn f b)(rn f l)y)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(a:=and_left _ _ _ data);eapply ex_elim;[exact(and_right _ _ _ data)|].
 pose(mv:=ArithmeticSourceModelWitnesses.under_binder G (And(Le(Var 0)(sh V))(And(erases(sh V)(sh H)(sh n)(sh t)(Var 0))(Endpoint.answer(sh V)(sh H)(sh n)(sh b)(sh l)(Var 0))))).
 apply(use _ S mv (Var 0));[pose proof(mv _ a)as c;rewrite erases_ren in c;exact c|
 eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Qed.
