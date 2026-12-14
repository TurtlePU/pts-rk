(** Numerical envelopes for fixed expressions built from addition,
    multiplication and exponentiation. These are native size comparisons,
    not object-language EA deduction data. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.

Module ElementaryTowerEnvelopes.

Lemma double_le_exp n : 2*n<=2^(n+1).
Proof. rewrite Nat.pow_add_r; cbn [Nat.pow]; pose proof (nat_le_exp n); nia. Qed.

Lemma operations_bound T a b : a<=T -> b<=T ->
  a+b<=tower 3 (T+1) /\ a*b<=tower 3 (T+1) /\ a^b<=tower 3 (T+1).
Proof.
  intros HA HB; pose proof (nat_le_exp T) as HE.
  assert (Hsum : a+b<=tower 1 (T+1)) by (cbn [tower]; pose proof (double_le_exp T); lia).
  assert (Hmul : a*b<=2^(2*T)).
  { replace (2*T) with (T+T) by lia; rewrite Nat.pow_add_r; apply Nat.mul_le_mono; lia. }
  assert (Hmul' : a*b<=tower 2 (T+1)).
  { eapply Nat.le_trans; [exact Hmul|]; cbn [tower]; apply Nat.pow_le_mono_r; [lia|apply double_le_exp]. }
  split; [eapply Nat.le_trans; [exact Hsum|apply tower_height_monotone; lia]|].
  split; [eapply Nat.le_trans; [exact Hmul'|apply tower_height_monotone; lia]|].
  assert (HP : a^b<=2^(T*T)).
  { eapply Nat.le_trans with (m:=(2^T)^b); [apply Nat.pow_le_mono_l; lia|].
    rewrite <-Nat.pow_mul_r; apply Nat.pow_le_mono_r; [lia|apply Nat.mul_le_mono_l,HB]. }
  eapply Nat.le_trans; [exact HP|].
  cbn [tower]; apply Nat.pow_le_mono_r; [lia|].
  eapply Nat.le_trans with (m:=2^(2*T)).
  - replace (2*T) with (T+T) by lia; rewrite Nat.pow_add_r; apply Nat.mul_le_mono; exact HE.
  - apply Nat.pow_le_mono_r; [lia|apply double_le_exp].
Qed.

Lemma fixed_extension h seed j a : tower j (tower h seed+a)<=tower (h+j) (seed+a).
Proof.
  replace (h+j) with (j+h) by lia; rewrite tower_composition.
  apply tower_monotone,tower_additive.
Qed.

Theorem shared_operations h seed a b : a<=tower h seed -> b<=tower h seed ->
  a+b<=tower (h+3) (seed+1) /\ a*b<=tower (h+3) (seed+1) /\ a^b<=tower (h+3) (seed+1).
Proof.
  intros HA HB; destruct (operations_bound _ _ _ HA HB) as [HS [HM HP]].
  pose proof (fixed_extension h seed 3 1); repeat split; lia.
Qed.

Inductive Expression : Type :=
| Input : nat -> Expression
| Constant : nat -> Expression
| Sum : Expression -> Expression -> Expression
| Product : Expression -> Expression -> Expression
| Power : Expression -> Expression -> Expression.

Fixpoint value e (v : nat->nat) : nat := match e with
  | Input i=>v i|Constant c=>c|Sum a b=>value a v+value b v
  | Product a b=>value a v*value b v|Power a b=>value a v^value b v end.
Fixpoint depth e : nat := match e with
  | Input _|Constant _=>0|Sum a b|Product a b|Power a b=>S (Nat.max (depth a) (depth b)) end.
Fixpoint constants e : nat := match e with
  | Input _=>0|Constant c=>c|Sum a b|Product a b|Power a b=>Nat.max (constants a) (constants b) end.

Lemma envelope_mono h seed a b : a<=b -> tower (h+3*a) (seed+a)<=tower (h+3*b) (seed+b).
Proof.
  intro H; eapply Nat.le_trans with (m:=tower (h+3*a) (seed+b));
    [apply tower_monotone; lia|apply tower_height_monotone; lia].
Qed.

Theorem expression_bound e : forall h seed v,(forall i,v i<=tower h seed) -> constants e<=seed ->
  value e v<=tower (h+3*depth e) (seed+depth e).
Proof.
  induction e; intros h seed v HV HC; cbn [constants value depth] in *.
  1: { rewrite !Nat.add_0_r; apply HV. }
  1: { rewrite !Nat.add_0_r; eapply Nat.le_trans; [exact HC|].
    change (tower 0 seed<=tower h seed); apply tower_height_monotone; lia. }
  all: pose proof (IHe1 h seed v HV ltac:(lia)) as HA;
    pose proof (IHe2 h seed v HV ltac:(lia)) as HB;
    pose proof (envelope_mono h seed (depth e1) (Nat.max (depth e1) (depth e2)) ltac:(lia)) as HA';
    pose proof (envelope_mono h seed (depth e2) (Nat.max (depth e1) (depth e2)) ltac:(lia)) as HB';
    destruct (shared_operations (h+3*Nat.max (depth e1) (depth e2))
      (seed+Nat.max (depth e1) (depth e2)) (value e1 v) (value e2 v) ltac:(lia) ltac:(lia)) as [HS [HM HP]];
    replace (h+3*S (Nat.max (depth e1) (depth e2))) with (h+3*Nat.max (depth e1) (depth e2)+3) by lia;
    replace (seed+S (Nat.max (depth e1) (depth e2))) with (seed+Nat.max (depth e1) (depth e2)+1) by lia;
    assumption.
Qed.

End ElementaryTowerEnvelopes.
Print Assumptions ElementaryTowerEnvelopes.double_le_exp.
Print Assumptions ElementaryTowerEnvelopes.operations_bound.
Print Assumptions ElementaryTowerEnvelopes.fixed_extension.
Print Assumptions ElementaryTowerEnvelopes.shared_operations.
Print Assumptions ElementaryTowerEnvelopes.envelope_mono.
Print Assumptions ElementaryTowerEnvelopes.expression_bound.
