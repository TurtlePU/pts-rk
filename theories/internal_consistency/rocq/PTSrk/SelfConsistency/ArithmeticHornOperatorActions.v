(** The bound is the only free parameter of the original positive checker
    operator. Local variables and the distinguished output are preserved. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality ArithmeticFormulaActions
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax ArithmeticPositiveSyntax ArithmeticBoundedHornOperator.
Module ArithmeticHornOperatorActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator.
Lemma witnesses_rename k : forall V p f,rename f (witnesses k V p)=
  witnesses k (rename_term f V) (rename (lift_many k f) p).
Proof. induction k;intros;cbn [witnesses rename];[reflexivity|].
  rewrite IHk,rename_shift,lift_many_next;reflexivity. Qed.
Lemma references_fixed ts k f : Forall (fun t=>term_bound t<=k) ts->
  rename (lift_many k f) (references ts)=references ts.
Proof. intro H;induction H;cbn [references rename rename_formula rename_term];[reflexivity|].
  rewrite (local_term k x f H),IHForall;reflexivity. Qed.
Lemma clause_rename V c f : rename (lift_rename f) (clause_operator (shift_term V) c)=
  clause_operator (shift_term (rename_term f V)) c.
Proof.
  unfold clause_operator;rewrite witnesses_rename,rename_shift.
  cbn [rename rename_formula rename_term].
  rewrite (local_term _ _ _ (head_bound c)).
  pose proof (lift_many_after (local_count c) (lift_rename f) 0) as E.
  cbn [lift_rename] in E;rewrite Nat.add_0_r in E;rewrite E.
  unfold tests;rewrite tests_fixed by apply guard_bounds.
  rewrite references_fixed by apply premise_bounds;reflexivity.
Qed.
Lemma operator_rename P V f : rename (lift_rename f) (operator P (shift_term V))=
  operator P (shift_term (rename_term f V)).
Proof. induction P;cbn [operator rename rename_formula];[reflexivity|].
  rewrite clause_rename,IHP;reflexivity. Qed.
End ArithmeticHornOperatorActions.
Print Assumptions ArithmeticHornOperatorActions.operator_rename.
