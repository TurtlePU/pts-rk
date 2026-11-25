(** A single fixed tower allowance for the four constructed application
    models and their stored table codes, from the four original carriers. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticElementaryApplicationSyntax.
Module ArithmeticElementaryApplicationBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticElementaryApplicationSyntax.ArithmeticElementaryApplicationSyntax.
Definition resource Q:=Add (seed Q) (Add (ArithmeticTypedModelSyntax.model_limit (seed Q))
 (ArithmeticTypedModelSyntax.storage (seed Q))).
Definition settings B V M A:=HereditaryNormalParameters B V M A Zero Zero Zero Zero.
Definition budget B V M A:=resource (settings B V M A).
Lemma resource_fields Q : resource Q=budget (syntax_bound Q) (normal_bound Q) (worker_bound Q) (entry_bound Q).
Proof. reflexivity. Qed.
Lemma resource_subst Q sigma : subst_term sigma (resource Q)=resource (subst_parameters sigma Q).
Proof. unfold resource;cbn [subst_term];rewrite seed_subst,ArithmeticTypedModelSyntax.model_limit_subst,
 ArithmeticTypedModelSyntax.storage_subst,!seed_subst;reflexivity. Qed.
Lemma budget_subst B V M A sigma : subst_term sigma (budget B V M A)=budget (subst_term sigma B)
 (subst_term sigma V) (subst_term sigma M) (subst_term sigma A).
Proof. unfold budget;rewrite resource_subst;reflexivity. Qed.
Definition fixed_height:=ArithmeticTermTowerBounds.height (budget (Var 0) (Var 1) (Var 2) (Var 3)).
Definition tower_bound G C B V M A
 (HB:derives G (Le B C)) (HV:derives G (Le V C)) (HM:derives G (Le M C)) (HA:derives G (Le A C)) :
 derives G (Le (budget B V M A) (ArithmeticTermTowerBounds.iterate fixed_height C)).
Proof.
 pose (sigma:=fun z=>match z with 0=>B|1=>V|2=>M|_=>A end).
 assert (HC:forall z,derives G (Le (sigma z) C)) by (intros [|[|[|z]]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (budget (Var 0) (Var 1) (Var 2) (Var 3)) G sigma C HC) as HR.
 rewrite budget_subst in HR;exact HR.
Defined.
Definition resource_bound G Q C
 (HB:derives G (Le (syntax_bound Q) C)) (HV:derives G (Le (normal_bound Q) C))
 (HM:derives G (Le (worker_bound Q) C)) (HA:derives G (Le (entry_bound Q) C)) :
 derives G (Le (resource Q) (ArithmeticTermTowerBounds.iterate fixed_height C)).
Proof. rewrite resource_fields;apply tower_bound;assumption. Defined.
Definition model_limit_cover G Q : derives G (Le (ArithmeticTypedModelSyntax.model_limit (seed Q)) (resource Q)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition storage_cover G Q : derives G (Le (ArithmeticTypedModelSyntax.storage (seed Q)) (resource Q)).
Proof. eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition syntax_cover G Q : derives G (Le (ArithmeticTypedModelSyntax.syntax_limit (seed Q)) (resource Q)).
Proof. eapply transitive;[|apply model_limit_cover];unfold ArithmeticTypedModelSyntax.model_limit;ArithmeticTypedModelSyntax.sum_cover. Defined.
Definition normal_cover G Q : derives G (Le (ArithmeticTypedModelSyntax.normal_limit (seed Q)) (resource Q)).
Proof. eapply transitive;[|apply model_limit_cover];unfold ArithmeticTypedModelSyntax.model_limit;ArithmeticTypedModelSyntax.sum_cover. Defined.
Definition worker_cover G Q : derives G (Le (seed Q) (resource Q)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition entry_cover G Q : derives G (Le (ArithmeticTypedModelSyntax.entry_limit (seed Q)) (resource Q)).
Proof. eapply transitive;[|apply model_limit_cover];unfold ArithmeticTypedModelSyntax.model_limit;ArithmeticTypedModelSyntax.sum_cover. Defined.
End ArithmeticElementaryApplicationBudget.
Print Assumptions ArithmeticElementaryApplicationBudget.resource_bound.
