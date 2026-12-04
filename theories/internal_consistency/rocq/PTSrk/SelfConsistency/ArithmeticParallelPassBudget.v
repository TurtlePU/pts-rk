(** One sweep spends 26 tower rows on the input to the next sweep.
    The seven auxiliary tables are elementary in the ambient bound. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticExponentLaws ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticFiniteSetActions ArithmeticTermTowerBounds
 ArithmeticParallelPassBounds ArithmeticParallelPassModels ArithmeticParallelPassExistence ArithmeticWorkerBodyRankOneOrigin ArithmeticWorkerBodyRankOneResult.
Module ArithmeticParallelPassBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticParallelPassModels.ArithmeticParallelPassModels ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Notation code:=ArithmeticWorkerBodyRankOneResult.code.
Definition expression_monotone t:forall G a b, (forall j,derives G (Le (a j) (b j)))->derives G (Le (subst_term a t) (subst_term b t)).
Proof. induction t;intros G a b H;cbn [subst_term];[apply H|apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone,IHt,H|
 apply ArithmeticAdditionOrder.monotone;[apply IHt1|apply IHt2];exact H|apply ArithmeticProductComparison.monotone;[apply IHt1|apply IHt2];exact H|apply ArithmeticExponentLaws.monotone,IHt,H]. Defined.
Lemma size_subst i w s:subst_term s (size i w)=size i (subst_term s w).
Proof. destruct i as [|[|[|[|[|[|[|i]]]]]]];cbn [size];[apply small_subst|apply raw_subst|apply scopes_subst|apply forms_subst|apply runs_subst|apply nodes_subst|apply sorts_subst|reflexivity]. Qed.
Lemma space_subst k w s:subst_term s (ArithmeticParallelPassExistence.space k w)=ArithmeticParallelPassExistence.space k (subst_term s w).
Proof. induction k;cbn [ArithmeticParallelPassExistence.space subst_term];[reflexivity|];unfold bound,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite IHk,size_subst;reflexivity. Qed.
Definition size_monotone G j w W (H:derives G (Le w W)):derives G (Le (size j w) (size j W)).
Proof. pose proof (expression_monotone (size j (Var 0)) G (fun _=>w) (fun _=>W) (fun _=>H)) as T;rewrite !size_subst in T;exact T. Defined.
Definition storage_height:=height (ArithmeticParallelPassExistence.space 7 (Var 0)).
Definition storage G w:derives G (Le (ArithmeticParallelPassExistence.space 7 w) (iterate storage_height w)).
Proof. pose proof (expression_bound (ArithmeticParallelPassExistence.space 7 (Var 0)) G (fun _=>w) w (fun _=>reflexive G w)) as T;rewrite space_subst in T;exact T. Qed.
Definition sweep_price G w n u (N:derives G (Le n w)) (U:derives G (Le u (code w))):derives G (Le (Add n u) (iterate 26 w)).
Proof.
 change (derives G (Le (Add n u) (iterate 2 (iterate 24 w)))).
 apply sum_bound;[eapply transitive;[exact N|apply increasing]|eapply transitive;[exact U|]].
 rewrite <-ArithmeticWorkerBodyRankOneOrigin.price_height;apply ArithmeticWorkerBodyRankOneResult.tower_bound.
Defined.
End ArithmeticParallelPassBudget.
Print Assumptions ArithmeticParallelPassBudget.storage.
Print Assumptions ArithmeticParallelPassBudget.sweep_price.
