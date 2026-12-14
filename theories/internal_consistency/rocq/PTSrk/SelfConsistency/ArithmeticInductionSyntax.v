(** Capture-avoiding prefix syntax for bounded course-of-values induction. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticFormulaSubstitution ArithmeticDomainSyntax ArithmeticDigitSubstitution.
Module ArithmeticInductionSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.
Definition insert A:=rename_formula (lift_rename S) A.
Definition row A i:=rename_formula (fun v=>match v with 0=>i|S k=>S k end) A.
Definition before A t:=BAll t (Imp (Le (Succ (Var 0)) (shift_term t)) A).
Definition past A:=before (insert A) (Var 0).
Definition progressive A:=All (Imp (past A) A).
Lemma rename_identity A : rename_formula (fun i=>i) A=A.
Proof. rewrite <-variables_substitution;apply subst_formula_identity. Qed.
Lemma row_zero A : row A 0=A.
Proof. unfold row;rewrite <-(rename_identity A) at 2;apply rename_formula_ext;intros [|i];reflexivity. Qed.
Lemma row_insert_one A : row (insert A) 1=shift_formula A.
Proof. unfold row,insert,shift_formula;rewrite rename_formula_comp;apply rename_formula_ext;intros [|i];reflexivity. Qed.
Lemma inst_insert A i : inst (Var i) (insert A)=row A i.
Proof. unfold insert,row;rewrite inst_variable,rename_formula_comp;apply rename_formula_ext;intros [|j];reflexivity. Qed.
Lemma inst_insert_term A t : subst_formula (lift_subst (replace_zero t)) (insert A)=A.
Proof. unfold insert;rewrite subst_rename_formula;rewrite <-(subst_formula_identity A) at 2;
  apply subst_formula_ext;intros [|i];reflexivity. Qed.
Lemma next_insert A : subst_formula (lift_subst next_subst) (insert A)=insert A.
Proof. unfold insert;rewrite subst_rename_formula;rewrite <-variables_substitution;
  apply subst_formula_ext;intros [|i];reflexivity. Qed.
Lemma before_rename A t f : rename_formula f (before A t)=
  before (rename_formula (lift_rename f) A) (rename_term f t).
Proof. unfold before,BAll;cbn [rename_formula rename_term];unfold shift_term;
  rewrite !rename_term_comp;reflexivity. Qed.
Lemma past_inst A t : inst t (past A)=before A t.
Proof. unfold inst,past,before,BAll;cbn [subst_formula subst_term replace_zero lift_subst];
  rewrite inst_insert_term;reflexivity. Qed.
Lemma past_next A : subst_formula next_subst (past A)=before (insert A) (Succ (Var 0)).
Proof. unfold past,before,BAll;cbn [subst_formula subst_term lift_subst next_subst];
  rewrite next_insert;reflexivity. Qed.
Lemma rename_bounded A (H:bounded A) : forall f,bounded (rename_formula f A).
Proof.
  induction H;intro f;cbn [rename_formula];try constructor;auto.
  - cbn [BAll rename_formula rename_term];
      replace (rename_term (lift_rename f) (shift_term t)) with (shift_term (rename_term f t))
      by (unfold shift_term;rewrite !rename_term_comp;reflexivity).
    apply bounded_all,IHbounded.
  - cbn [BEx rename_formula rename_term];
      replace (rename_term (lift_rename f) (shift_term t)) with (shift_term (rename_term f t))
      by (unfold shift_term;rewrite !rename_term_comp;reflexivity).
    apply bounded_ex,IHbounded.
Qed.
Lemma past_bounded A : bounded A->bounded (past A).
Proof. intro H;unfold past,before;apply bounded_all,bounded_imp;[constructor|apply rename_bounded,H]. Qed.
End ArithmeticInductionSyntax.
Print Assumptions ArithmeticInductionSyntax.past_bounded.
