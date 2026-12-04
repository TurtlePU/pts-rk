(** A fixed tower allowance for the helper models. Its inputs are the
    retained origin bound, amount, worker-shift cover and prefix-data floor;
    this storage estimate is not the recursively iterated worker bound. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticFiniteSetActions ArithmeticTermTowerBounds
 ArithmeticTypingOffsetLimits ArithmeticTypingOffsetLimitActions.
Module ArithmeticTypingOffsetModelBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticTypingOffsetLimits.ArithmeticTypingOffsetLimits ArithmeticTypingOffsetLimitActions.ArithmeticTypingOffsetLimitActions.
Definition storage C d W F:=capacity (Succ (model_limit C d W F)).
Lemma storage_subst C d W F f : subst_term f (storage C d W F)=
 storage (subst_term f C) (subst_term f d) (subst_term f W) (subst_term f F).
Proof. unfold storage;change (capacity (Succ (subst_term f (model_limit C d W F)))=capacity (Succ (model_limit (subst_term f C) (subst_term f d) (subst_term f W) (subst_term f F)))).
 rewrite model_limit_subst;reflexivity. Qed.
Definition height:=ArithmeticTermTowerBounds.height (storage (Var 0) (Var 1) (Var 2) (Var 3)).
Definition bound G C d W F X (HC:derives G (Le C X)) (HD:derives G (Le d X))
 (HW:derives G (Le W X)) (HF:derives G (Le F X)) :
 derives G (Le (storage C d W F) (ArithmeticTermTowerBounds.iterate height X)).
Proof.
 pose (sigma:=fun i=>match i with 0=>C|1=>d|2=>W|_=>F end).
 assert (HS:forall i,derives G (Le (sigma i) X)) by (intros [|[|[|i]]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (storage (Var 0) (Var 1) (Var 2) (Var 3)) G sigma X HS) as H.
 rewrite storage_subst in H;exact H.
Defined.
End ArithmeticTypingOffsetModelBudget.
Print Assumptions ArithmeticTypingOffsetModelBudget.bound.
