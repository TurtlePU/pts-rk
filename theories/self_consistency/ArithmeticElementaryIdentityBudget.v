(** Fixed-height bounds for the identity carrier and its actual table codes.
    These are storage bounds, not the final source-worker time bound. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
  ArithmeticFiniteSetActions ArithmeticVariableListBounds ArithmeticTermTowerBounds.
Module ArithmeticElementaryIdentityBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticVariableListBounds.ArithmeticVariableListBounds ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Definition table_bound N:=capacity (Succ (limit N)).
Definition carrier_height:=height (limit (Var 0)).
Definition table_height:=height (table_bound (Var 0)).
Lemma carrier_height_exact : carrier_height=39.
Proof. reflexivity. Qed.
Lemma table_height_exact : table_height=44.
Proof. reflexivity. Qed.
Lemma table_bound_subst N s : subst_term s (table_bound N)=table_bound (subst_term s N).
Proof. unfold table_bound,capacity;cbn [subst_term];rewrite limit_subst;reflexivity. Qed.
Definition carrier_budget G N : derives G (Le (limit N) (iterate carrier_height N)).
Proof.
  pose proof (expression_bound (limit (Var 0)) G (fun _=>N) N (fun _=>reflexive G N)) as H.
  rewrite limit_subst in H;exact H.
Defined.
Definition tables_budget G N : derives G (Le (table_bound N) (iterate table_height N)).
Proof.
  pose proof (expression_bound (table_bound (Var 0)) G (fun _=>N) N (fun _=>reflexive G N)) as H.
  rewrite table_bound_subst in H;exact H.
Defined.
End ArithmeticElementaryIdentityBudget.
Print Assumptions ArithmeticElementaryIdentityBudget.carrier_budget.
Print Assumptions ArithmeticElementaryIdentityBudget.tables_budget.
