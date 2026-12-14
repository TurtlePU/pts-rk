(** The chosen term on the actual receiver is scoped at the destination depth. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFormationGraph Require CutSpine.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticSourceModelWitnesses
 ArithmeticFormulaActions ArithmeticDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition result mode (e w:env) n t:=BEx(e 7)
 (And (CutSpine.act_term mode (act S e)(shift_term(w 5))(shift_term(w 4))(shift_term t)(Var 0))
 (fact (shift_term(e 6))(Succ(shift_term(e 5)))Scope[shift_term n;Var 0])).
Lemma moved mode e w n t f:rename_formula f(result mode e w n t)=result mode(act f e)(act f w)(rn f n)(rn f t).
Proof.
 destruct mode;unfold result,BEx,CutSpine.act_term,act;
 cbn [rename_formula];rewrite ?ArithmeticOffsetShiftProgram.fact_rename,!fact_rename;
 cbn [map rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity.
Qed.
Lemma put G mode e w n t y (paid:derives G(Le y(e 7)))
 (action:derives G(CutSpine.act_term mode e(w 5)(w 4)t y))
 (scope:derives G(fact(e 6)(Succ(e 5))Scope[n;y])):derives G(result mode e w n t).
Proof.
 apply(ex_intro _ _ y);destruct mode;unfold inst,result,BEx,CutSpine.act_term,act;
 cbn [subst_formula];rewrite ?ArithmeticOffsetShiftProgram.fact_subst,!fact_subst;
 cbn [map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ paid(and_intro _ _ _ action scope)).
Qed.
Theorem read G mode e w n t Z (packet:derives G(result mode e w n t))
 (use:forall J f,mv G J f->forall y,derives J(Le y(rn f(e 7)))->
   derives J(CutSpine.act_term mode(act f e)(rn f(w 5))(rn f(w 4))(rn f t)y)->
   derives J(fact(rn f(e 6))(Succ(rn f(e 5)))Scope[rn f n;y])->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact packet|].
 match goal with |-derives (?A :: ?I) _=>pose(row:=here I A)end.
 exact(use _ S(ArithmeticSourceModelWitnesses.under_binder _ _)(Var 0)
  (and_left _ _ _ row)(and_left _ _ _(and_right _ _ _ row))(and_right _ _ _(and_right _ _ _ row))).
Qed.
Print Assumptions read.
