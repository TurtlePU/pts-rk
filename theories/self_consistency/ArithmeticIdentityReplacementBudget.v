(** Fixed-height STORAGE bounds for the actual identity-replacement models.
    This does not assert the final worker running-time or source-selection bound. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
  ArithmeticFiniteSetActions ArithmeticVariableListBounds ArithmeticVariableEnvironmentProgram ArithmeticIdentityReplacementModels ArithmeticTermTowerBounds.
Module ArithmeticIdentityReplacementBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticVariableListBounds.ArithmeticVariableListBounds ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Definition worker V:=limit (limit V).
Definition worker_table V:=capacity (Succ (worker V)).
Definition entries V:=ArithmeticIdentityReplacementModels.aux_bound (limit V) (worker V).
Definition entry_table V:=capacity (Succ (entries V)).
Definition worker_height:=height (worker (Var 0)).
Definition worker_table_height:=height (worker_table (Var 0)).
Definition entry_height:=height (entries (Var 0)).
Definition entry_table_height:=height (entry_table (Var 0)).
Lemma worker_height_exact : worker_height=66.
Proof. reflexivity. Qed.
Lemma worker_table_height_exact : worker_table_height=71.
Proof. reflexivity. Qed.
Lemma entry_height_exact : entry_height=93.
Proof. reflexivity. Qed.
Lemma entry_table_height_exact : entry_table_height=98.
Proof. reflexivity. Qed.
Lemma worker_subst V s : subst_term s (worker V)=worker (subst_term s V).
Proof. unfold worker;rewrite !limit_subst;reflexivity. Qed.
Lemma worker_table_subst V s : subst_term s (worker_table V)=worker_table (subst_term s V).
Proof. unfold worker_table,capacity;cbn [subst_term];rewrite worker_subst;reflexivity. Qed.
Lemma entries_subst V s : subst_term s (entries V)=entries (subst_term s V).
Proof. unfold entries,ArithmeticIdentityReplacementModels.aux_bound;rewrite ArithmeticVariableEnvironmentProgram.query_subst;
  cbn [subst_term];rewrite limit_subst,worker_subst;reflexivity. Qed.
Lemma entry_table_subst V s : subst_term s (entry_table V)=entry_table (subst_term s V).
Proof. unfold entry_table,capacity;cbn [subst_term];rewrite entries_subst;reflexivity. Qed.
Definition worker_budget G V : derives G (Le (worker V) (iterate worker_height V)).
Proof. pose proof (expression_bound (worker (Var 0)) G (fun _=>V) V (fun _=>reflexive G V)) as H;rewrite worker_subst in H;exact H. Defined.
Definition worker_table_budget G V : derives G (Le (worker_table V) (iterate worker_table_height V)).
Proof. pose proof (expression_bound (worker_table (Var 0)) G (fun _=>V) V (fun _=>reflexive G V)) as H;rewrite worker_table_subst in H;exact H. Defined.
Definition entry_budget G V : derives G (Le (entries V) (iterate entry_height V)).
Proof. pose proof (expression_bound (entries (Var 0)) G (fun _=>V) V (fun _=>reflexive G V)) as H;rewrite entries_subst in H;exact H. Defined.
Definition entry_table_budget G V : derives G (Le (entry_table V) (iterate entry_table_height V)).
Proof. pose proof (expression_bound (entry_table (Var 0)) G (fun _=>V) V (fun _=>reflexive G V)) as H;rewrite entry_table_subst in H;exact H. Defined.
End ArithmeticIdentityReplacementBudget.
Print Assumptions ArithmeticIdentityReplacementBudget.entry_table_budget.
