(** Finite clause assignments and the bounds of their fresh variables. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticFormulaSubstitution ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedBlockSubstitution.
Module ArithmeticClauseAssignments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution.
Definition extend k (s:nat->term) i := if i <? k then Var i else s (i-k).
Lemma extend_before k s i : i<k->extend k s i=Var i.
Proof. intro H;unfold extend;apply Nat.ltb_lt in H;rewrite H;reflexivity. Qed.
Lemma extend_after k s i : extend k s (k+i)=s i.
Proof. unfold extend;rewrite (proj2 (Nat.ltb_ge (k+i) k) ltac:(lia));f_equal;lia. Qed.
Lemma extend_tail k s A : subst_formula (tail k (extend k s)) A=subst_formula s A.
Proof. apply subst_formula_ext;intro i;apply extend_after. Qed.
Lemma extend_tail_term k s t : subst_term (tail k (extend k s)) t=subst_term s t.
Proof. apply subst_term_ext;intro i;apply extend_after. Qed.
Lemma term_fixed t : forall k s,term_bound t<=k->subst_term (extend k s) t=t.
Proof.
  induction t;intros k s H;cbn [term_bound] in H;cbn [subst_term];f_equal;auto;
    try (apply extend_before;lia);first [apply IHt1|apply IHt2];lia.
Qed.
Lemma term_up k s t : subst_term (extend k s) (up k t)=subst_term s t.
Proof. unfold up;rewrite subst_rename_term;apply subst_term_ext;intro i;apply extend_after. Qed.
Lemma up_next k t : up k (shift_term t)=up (S k) t.
Proof. unfold up,shift_term;rewrite rename_term_comp;apply rename_term_ext;intro i;lia. Qed.
Definition variable_bound k : forall V G i,i<k->
  derives (context k V G) (Le (Var i) (up k V)).
Proof.
  induction k;intros V G i Hi;[exfalso;lia|].
  cbn [context];rewrite <-up_next.
  destruct (lt_dec i k) as [H|H];[apply IHk,H|].
  assert (E:i=k) by lia;subst i.
  pose proof (push k (shift_term V) (Le (Var 0) (shift_term V)::map shift_formula G)
    _ (here _ _)) as D.
  unfold raise in D;cbn [rename_formula rename_term] in D;rewrite Nat.add_0_r in D;exact D.
Defined.
End ArithmeticClauseAssignments.
Print Assumptions ArithmeticClauseAssignments.variable_bound.
