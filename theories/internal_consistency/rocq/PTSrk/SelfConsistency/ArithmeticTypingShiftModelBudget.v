(** Fixed-height bounds on the storage needed for typing transport.
    These do not bound the full normalization or raw history-plan search. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
 ArithmeticFiniteSetActions ArithmeticTermTowerBounds ArithmeticTypingShiftModelLimits ArithmeticTypingShiftModelSyntax ArithmeticTypingShiftModelHeights.
Module ArithmeticTypingShiftModelBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticTypingShiftModelLimits.ArithmeticTypingShiftModelLimits
 ArithmeticTypingShiftModelSyntax.ArithmeticTypingShiftModelSyntax.
Definition carrier_height:=height (model_limit (Var 0)).
Definition storage B:=capacity (Succ (model_limit B)).
Definition storage_height:=height (storage (Var 0)).
Lemma storage_rename B f : rename_term f (storage B)=storage (rename_term f B).
Proof. unfold storage;rewrite capacity_rename;cbn [rename_term];rewrite model_limit_rename;reflexivity. Qed.
Lemma storage_subst B f : subst_term f (storage B)=storage (subst_term f B).
Proof. unfold storage;rewrite capacity_subst;cbn [subst_term];rewrite model_limit_subst;reflexivity. Qed.
Definition carrier_budget G B : derives G (Le (model_limit B) (iterate carrier_height B)).
Proof. pose proof (expression_bound (model_limit (Var 0)) G (fun _=>B) B (fun _=>reflexive G B)) as H;
 rewrite model_limit_subst in H;exact H. Defined.
Definition storage_budget G B : derives G (Le (storage B) (iterate storage_height B)).
Proof. pose proof (expression_bound (storage (Var 0)) G (fun _=>B) B (fun _=>reflexive G B)) as H;
 rewrite storage_subst in H;exact H. Defined.
Lemma carrier_height_exact : carrier_height=197.
Proof. apply ArithmeticTypingShiftModelHeights.model_height. Qed.
Lemma storage_height_exact : storage_height=202.
Proof. change (1+(3+Nat.max 2 (1+carrier_height))=202);rewrite carrier_height_exact;reflexivity. Qed.
End ArithmeticTypingShiftModelBudget.
Print Assumptions ArithmeticTypingShiftModelBudget.carrier_budget.
Print Assumptions ArithmeticTypingShiftModelBudget.storage_budget.
