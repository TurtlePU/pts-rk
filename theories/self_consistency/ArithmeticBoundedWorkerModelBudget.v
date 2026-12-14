(** A fixed syntax-computed tower allowance bounds all model storage.
    This bounds helper tables; the sharper recursive data budget is separate. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticFiniteSetActions ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions.
Module ArithmeticBoundedWorkerModelBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticBoundedWorkerLimits.ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions.ArithmeticBoundedWorkerLimitActions.
Definition reduced A C:=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters A Zero C Zero Zero Zero Zero Zero.
Definition storage A C L:=capacity (Succ (model_limit (reduced A C) L)).
Lemma storage_subst A C L f : subst_term f (storage A C L)=storage (subst_term f A) (subst_term f C) (subst_term f L).
Proof. unfold storage;change (capacity (Succ (subst_term f (model_limit (reduced A C) L)))=capacity (Succ (model_limit (reduced (subst_term f A) (subst_term f C)) (subst_term f L))));rewrite model_limit_subst;reflexivity. Qed.
Lemma storage_fields Q L : capacity (Succ (model_limit Q L))=storage (ArithmeticHereditaryNormalSetup.syntax_bound Q) (source_size Q) L.
Proof. reflexivity. Qed.
Definition height:=ArithmeticTermTowerBounds.height (storage (Var 0) (Var 1) (Var 2)).
Definition bound G Q L X (HA:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound Q) X))
 (HC:derives G (Le (source_size Q) X)) (HL:derives G (Le L X)) :
 derives G (Le (capacity (Succ (model_limit Q L))) (ArithmeticTermTowerBounds.iterate height X)).
Proof.
 rewrite storage_fields.
 pose (sigma:=fun i=>match i with 0=>ArithmeticHereditaryNormalSetup.syntax_bound Q|1=>source_size Q|_=>L end).
 assert (HS:forall i,derives G (Le (sigma i) X)) by (intros [|[|i]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (storage (Var 0) (Var 1) (Var 2)) G sigma X HS) as H.
 rewrite storage_subst in H;exact H.
Defined.
End ArithmeticBoundedWorkerModelBudget.
Print Assumptions ArithmeticBoundedWorkerModelBudget.bound.
