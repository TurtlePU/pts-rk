(** Fixed-height STORAGE bounds for all lookup-completion carriers/tables.
    No claim about complete normalization or raw history-selection work. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticContextLookupModelSyntax.
Module ArithmeticContextLookupBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticContextLookupModelSyntax.ArithmeticContextLookupModelSyntax.
Definition output_height:=height (offset_limit (Var 0)).
Lemma output_height_exact : output_height=36.
Proof. reflexivity. Qed.
Definition output_budget G B : derives G (Le (offset_limit B) (iterate output_height B)).
Proof. pose proof (expression_bound (offset_limit (Var 0)) G (fun _=>B) B (fun _=>reflexive G B)) as H;
 rewrite offset_limit_subst in H;exact H. Defined.
Definition completion_height:=height (completion_limit (Var 0)).
Lemma completion_height_exact : completion_height=76.
Proof. reflexivity. Qed.
Definition completion_budget G B : derives G (Le (completion_limit B) (iterate completion_height B)).
Proof. pose proof (expression_bound (completion_limit (Var 0)) G (fun _=>B) B (fun _=>reflexive G B)) as H;
 rewrite completion_limit_subst in H;exact H. Defined.
Definition storage_height:=height (storage (Var 0)).
Lemma storage_height_exact : storage_height=83.
Proof. reflexivity. Qed.
Definition storage_budget G B : derives G (Le (storage B) (iterate storage_height B)).
Proof. pose proof (expression_bound (storage (Var 0)) G (fun _=>B) B (fun _=>reflexive G B)) as H;
 rewrite storage_subst in H;exact H. Defined.
End ArithmeticContextLookupBudget.
Print Assumptions ArithmeticContextLookupBudget.output_budget.
Print Assumptions ArithmeticContextLookupBudget.completion_budget.
Print Assumptions ArithmeticContextLookupBudget.storage_budget.
