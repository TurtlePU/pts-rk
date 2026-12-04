(** Numerical budget for structural compilation, independent of the
    normalization and native-witness developments. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.

Module ExplicitCompilerBudget.

Definition step_budget N B := (B+N+32)^(2*N+16).
Fixpoint budget N h := match h with 0 => N+32 | S k => step_budget N (budget N k) end.

Lemma power_at_least_one x h : 1 <= x -> 1 <= x^h.
Proof. intro H; induction h; cbn [Nat.pow]; nia. Qed.
Lemma self_power x h : 1 <= x -> 1 <= h -> x <= x^h.
Proof.
  intros HX HH; rewrite <- (Nat.pow_1_r x) at 1; apply Nat.pow_le_mono_r; lia.
Qed.
Lemma step_budget_self N B : B <= step_budget N B.
Proof.
  unfold step_budget; eapply Nat.le_trans; [|apply self_power]; lia.
Qed.
Lemma step_budget_seed N B : N+32 <= step_budget N B.
Proof.
  unfold step_budget; eapply Nat.le_trans; [|apply self_power]; lia.
Qed.
Lemma step_budget_monotone N x y : x <= y -> step_budget N x <= step_budget N y.
Proof. intro H; unfold step_budget; apply Nat.pow_le_mono_l; lia. Qed.
Lemma budget_seed N h : N+32 <= budget N h.
Proof. destruct h; cbn [budget]; [lia|apply step_budget_seed]. Qed.
Lemma budget_monotone N i j : i <= j -> budget N i <= budget N j.
Proof.
  intro H; induction H; [reflexivity|].
  eapply Nat.le_trans; [exact IHle|apply step_budget_self].
Qed.

Lemma polynomial_budget N B : 100*(B+N+2)^4 <= step_budget N B.
Proof.
  set (C:=B+N+32).
  assert (H1 : (B+N+2)^4 <= C^4) by (apply Nat.pow_le_mono_l;unfold C;lia).
  assert (H2 : 100 <= C^2) by (unfold C;cbn [Nat.pow];nia).
  eapply Nat.le_trans with (m:=C^6).
  - replace 6 with (2+4) by lia; rewrite Nat.pow_add_r; nia.
  - unfold step_budget; fold C; apply Nat.pow_le_mono_r; unfold C; lia.
Qed.

Lemma exponential_budget N B :
  (B+3)*(N*N+3)^N + 100*(B+N+2)^4 <= step_budget N B.
Proof.
  set (C:=B+N+32).
  assert (HC : 32 <= C) by (unfold C;lia).
  assert (HN : N*N+3 <= C^2) by (unfold C;cbn [Nat.pow];nia).
  assert (HE : (N*N+3)^N <= C^(2*N)).
  { rewrite Nat.pow_mul_r; apply Nat.pow_le_mono_l; exact HN. }
  assert (H1 : (B+3)*(N*N+3)^N <= C^(2*N+1)).
  { rewrite Nat.pow_add_r, Nat.pow_1_r; unfold C in *; nia. }
  assert (H2 : 100*(B+N+2)^4 <= C^6).
  { assert (HX : (B+N+2)^4 <= C^4) by (apply Nat.pow_le_mono_l;unfold C;lia).
    assert (HY : 100 <= C^2) by (cbn [Nat.pow];nia).
    replace 6 with (2+4) by lia; rewrite Nat.pow_add_r; nia. }
  assert (H3 : C^(2*N+1) <= C^(2*N+6)) by (apply Nat.pow_le_mono_r;lia).
  assert (H4 : C^6 <= C^(2*N+6)) by (apply Nat.pow_le_mono_r;lia).
  eapply Nat.le_trans with (m:=C^(2*N+7)).
  - replace (2*N+7) with (S(2*N+6)) by lia.
    rewrite (Nat.pow_succ_r' C (2*N+6)).
    eapply Nat.le_trans with (m:=2*C^(2*N+6)); [lia|].
    apply Nat.mul_le_mono_r; lia.
  - unfold step_budget; fold C; apply Nat.pow_le_mono_r;lia.
Qed.

Lemma double_le_power x : 2 <= x -> 2*x <= 2^x.
Proof.
  intro H; induction H; [reflexivity|].
  rewrite Nat.pow_succ_r'; nia.
Qed.

Theorem step_budget_tower N B : N+32 <= B -> step_budget N B <= tower 3 B.
Proof.
  intro HB; assert (HX : 2 <= B) by lia.
  pose proof (double_le_power B HX) as H2.
  assert (HBase : B+N+32 <= 2^B) by lia.
  assert (HExponent : 2*N+16 <= 2^B) by lia.
  eapply Nat.le_trans with (m:=(2^B)^(2^B)).
  - unfold step_budget; apply Nat.pow_le_mono; lia.
  - rewrite <- Nat.pow_mul_r.
    change (2^(B*2^B) <= 2^(2^(2^B))).
    apply Nat.pow_le_mono_r; [lia|].
    eapply Nat.le_trans with (m:=2^(2*B)).
    + replace (2*B) with (B+B) by lia; rewrite Nat.pow_add_r; nia.
    + apply Nat.pow_le_mono_r; lia.
Qed.

Theorem budget_tower N h : budget N h <= tower (3*h) (N+32).
Proof.
  induction h; [reflexivity|].
  eapply Nat.le_trans; [apply step_budget_tower,budget_seed|].
  eapply Nat.le_trans; [apply tower_monotone;exact IHh|].
  rewrite <- tower_composition; replace (3*S h) with (3+3*h) by lia; reflexivity.
Qed.

End ExplicitCompilerBudget.
Print Assumptions ExplicitCompilerBudget.exponential_budget.
Print Assumptions ExplicitCompilerBudget.budget_tower.
