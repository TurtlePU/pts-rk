(** A fixed elementary allowance on the actual context and subject codes
    does not bound intermediate normalized classifiers, even with final
    sort zero and normal inputs in an original well-formed context. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Ranks Reduction Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime Greedy.
From PTSrk.SelfConsistency Require Import NeutralClassifierTowerSource NeutralClassifierTowerCost ElementaryTowerEnvelopes.
Module NeutralClassifierTowerObstruction.
Import ElementaryTowerEnvelopes.ElementaryTowerEnvelopes NeutralClassifierTowerSource.NeutralClassifierTowerSource NeutralClassifierTowerCost.NeutralClassifierTowerCost.
Definition syntax_budget:=let c:=Constant in let b:=Power (c 2) (Sum (Input 0) (c 8)) in let t:=Sum b (c 5) in
 Sum (c 4) (Product (c 2) (Power (c 2) (Product (c 6) (Power (c 4) (Product (Product (c 5) t) t))))).
Lemma budget_value k:value syntax_budget (fun _=>k)=code_budget k.
Proof. reflexivity. Qed.
Lemma linear_lower j:2*j+2<=tower j 2.
Proof.
 induction j;[reflexivity|cbn [tower];eapply Nat.le_trans;[|apply Nat.pow_le_mono_r;[lia|exact IHj]]].
 assert (H:forall m,2*m+4<=2^(2*m+2)).
 {intro m;induction m;[reflexivity|replace (2*S m+2) with (S (S (2*m+2))) by lia;rewrite !Nat.pow_succ_r';lia]. }
 pose proof (H j);lia.
Qed.
Lemma tower_strict h u v:u<v->tower h u<tower h v.
Proof. intro E;induction h;[exact E|cbn [tower];apply Nat.pow_lt_mono_r;lia]. Qed.
Lemma outruns a c:exists k,tower a (k+c)<tower k 2.
Proof.
 exists (a+(a+c+2));rewrite (tower_composition a (a+c+2) 2);apply tower_strict;pose proof (linear_lower (a+c+2));lia.
Qed.
Theorem exceeds h:exists k,tower h (code_input k)<nodes (result_type k op seed).
Proof.
 set (d:=depth syntax_budget);destruct (outruns (h+3*d) (8+d)) as [k L];exists k.
 pose proof (expression_bound syntax_budget 0 (k+8) (fun _=>k) ltac:(intro i;cbn [tower];lia) ltac:(change (8<=k+8);lia)) as B.
 rewrite budget_value in B;fold d in B;change (code_budget k<=tower (3*d) (k+8+d)) in B.
 pose proof (tower_monotone h _ _ (Nat.le_trans _ _ _ (input_codes k) B)) as H.
 rewrite <-tower_composition in H;replace (k+8+d) with (k+(8+d)) in H by lia.
 destruct (hidden k) as [_ [_ E]];rewrite E;lia.
Qed.
End NeutralClassifierTowerObstruction.
Print Assumptions NeutralClassifierTowerObstruction.exceeds.
