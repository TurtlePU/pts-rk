(** Bounded least-relation certificates commute with arbitrary arithmetic
    substitution. This permits actual finite models inside induction formulas. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality ArithmeticFormulaSubstitution
  ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPositiveSyntax ArithmeticPositiveActions
  ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticFiniteIntersection ArithmeticPositiveClosureSyntax.
Module ArithmeticLeastModelSubstitution.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticPositiveActions.ArithmeticPositiveActions ArithmeticFiniteSets.ArithmeticFiniteSets
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteIntersection.ArithmeticFiniteIntersection
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax.
Lemma rename_substitute p : forall f s,rename f (substitute s p)=
  substitute (fun i=>rename_term f (s i)) p.
Proof.
  induction p;intros;cbn [rename substitute];rewrite ?rename_subst_formula,?rename_subst_term,?IHp1,?IHp2;
    try reflexivity;f_equal;rewrite IHp;apply substitute_ext;intros [|i];cbn [lift_subst rename_term lift_rename];
    try reflexivity;rewrite rename_shift;reflexivity.
Qed.
Lemma insert_subst p s : substitute (lift_subst (lift_subst s)) (ArithmeticPositiveActions.insert p)=
  ArithmeticPositiveActions.insert (substitute (lift_subst s) p).
Proof.
  unfold ArithmeticPositiveActions.insert;rewrite substitute_rename,rename_substitute.
  apply substitute_ext;intros [|i];cbn [lift_subst lift_rename];[reflexivity|rewrite rename_shift;reflexivity].
Qed.
Lemma formula_insert_subst A s : subst_formula (lift_subst (lift_subst s)) (ArithmeticInductionSyntax.ArithmeticInductionSyntax.insert A)=
  ArithmeticInductionSyntax.ArithmeticInductionSyntax.insert (subst_formula (lift_subst s) A).
Proof.
  unfold ArithmeticInductionSyntax.ArithmeticInductionSyntax.insert;rewrite subst_rename_formula,rename_subst_formula.
  apply subst_formula_ext;intros [|i];cbn [lift_subst lift_rename];[reflexivity|rewrite rename_shift;reflexivity].
Qed.
Lemma candidate_subst p n s : subst_formula (lift_subst s) (candidate p n)=
  candidate (substitute (lift_subst s) p) (subst_term s n).
Proof. unfold candidate;rewrite closed_subst,insert_subst,lift_shift;reflexivity. Qed.
Lemma meet_subst C n s : subst_formula (lift_subst s) (meet C n)=
  meet (subst_formula (lift_subst s) C) (subst_term s n).
Proof.
  unfold meet,BAll;cbn [subst_formula subst_term lift_subst].
  rewrite formula_insert_subst,member_subst,!lift_shift;reflexivity.
Qed.
Lemma least_subst p T n s : subst_formula s (least p T n)=
  least (substitute (lift_subst s) p) (subst_term s T) (subst_term s n).
Proof. unfold least;rewrite realizes_subst,meet_subst,candidate_subst;reflexivity. Qed.
Lemma least_bounded p T n : bounded_expression p->bounded (least p T n).
Proof. intro H;apply realizes_bounded,meet_bounded,candidate_bounded,H. Qed.
End ArithmeticLeastModelSubstitution.
Print Assumptions ArithmeticLeastModelSubstitution.least_subst.
Print Assumptions ArithmeticLeastModelSubstitution.least_bounded.
