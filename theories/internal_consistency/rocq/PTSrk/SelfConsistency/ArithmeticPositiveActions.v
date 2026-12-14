(** Capture-avoiding syntax actions on positive relation operators. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality
  ArithmeticFormulaSubstitution ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticPositiveSyntax.
Module ArithmeticPositiveActions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticDomainSyntax.ArithmeticDomainSyntax
  ArithmeticSubstitutionComposition.ArithmeticSubstitutionComposition ArithmeticPositiveSyntax.ArithmeticPositiveSyntax.
Lemma rename_ext p : forall f g,(forall i,f i=g i)->rename f p=rename g p.
Proof.
  induction p;intros f g E;cbn [rename];f_equal;try (apply rename_formula_ext;exact E);
    try (apply rename_term_ext;exact E);auto;
    apply IHp;intros [|i];cbn [lift_rename];auto.
Qed.
Lemma substitute_ext p : forall f g,(forall i,f i=g i)->substitute f p=substitute g p.
Proof.
  induction p;intros f g E;cbn [substitute];f_equal;try (apply subst_formula_ext;exact E);
    try (apply subst_term_ext;exact E);auto;
    apply IHp;intros [|i];cbn [lift_subst];try reflexivity;rewrite E;reflexivity.
Qed.
Lemma rename_comp p : forall f g,rename f (rename g p)=rename (fun i=>f (g i)) p.
Proof.
  induction p;intros;cbn [rename];rewrite ?rename_formula_comp,?rename_term_comp,?IHp1,?IHp2;
    try reflexivity;f_equal;rewrite IHp;apply rename_ext;intros [|i];reflexivity.
Qed.
Lemma substitute_rename p : forall s f,substitute s (rename f p)=substitute (fun i=>s (f i)) p.
Proof.
  induction p;intros;cbn [rename substitute];rewrite ?subst_rename_formula,?subst_rename_term,?IHp1,?IHp2;
    try reflexivity;f_equal;rewrite IHp;apply substitute_ext;intros [|i];reflexivity.
Qed.
Lemma variables p : forall f,substitute (fun i=>Var (f i)) p=rename f p.
Proof.
  induction p;intros;cbn [rename substitute];rewrite ?variables_substitution,?term_variables,?IHp1,?IHp2;
    try reflexivity;f_equal;rewrite <-IHp;apply substitute_ext;intros [|i];reflexivity.
Qed.
Lemma substitute_identity p : substitute Var p=p.
Proof.
  induction p;cbn [substitute];rewrite ?subst_formula_identity,?subst_term_identity,?IHp1,?IHp2;
    try reflexivity;f_equal;rewrite <-IHp at 2;apply substitute_ext;intros [|i];reflexivity.
Qed.
Definition insert p := rename (lift_rename S) p.
Lemma insert_inst p t : substitute (lift_subst (replace_zero t)) (insert p)=p.
Proof.
  unfold insert;rewrite substitute_rename;rewrite <-(substitute_identity p) at 2.
  apply substitute_ext;intros [|i];reflexivity.
Qed.
Lemma insert_rename p f : rename (lift_rename (lift_rename f)) (insert p)=insert (rename (lift_rename f) p).
Proof. unfold insert;rewrite !rename_comp;apply rename_ext;intros [|i];reflexivity. Qed.
Lemma two_insert_inst p : substitute (replace_zero (Var 1)) (insert (insert p))=rename S p.
Proof. unfold insert;rewrite !substitute_rename;rewrite <-variables;apply substitute_ext;intros [|i];reflexivity. Qed.
End ArithmeticPositiveActions.
Print Assumptions ArithmeticPositiveActions.insert_inst.
Print Assumptions ArithmeticPositiveActions.two_insert_inst.
