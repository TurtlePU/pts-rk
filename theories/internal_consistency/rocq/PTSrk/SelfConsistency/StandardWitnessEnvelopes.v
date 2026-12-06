(** Fixed tower-height overhead for executable standard witnesses, their
    execution, and the complete pullback witness list. The supplied-tower
    comparison still requires original-source bounds for all input budgets. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationSyntaxBounds
  CertificateConversionBounds StandardReductionPrograms StandardTransportWitnesses
  StandardHeadCosts StandardProgramCosts ElementaryTowerEnvelopes.

Module StandardWitnessEnvelopes.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  CertificateConversionBounds.CertificateConversionBounds StandardReductionPrograms.StandardReductionPrograms
  StandardTransportWitnesses.StandardTransportWitnesses StandardHeadCosts.StandardHeadCosts
  StandardProgramCosts.StandardProgramCosts ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Definition parameters S K P i := match i with 0=>S|1=>K|2=>P|_=>0 end.
Definition growth base s k := Power s (Power (Constant base) k).
Definition head_expression x :=
  Sum (Sum (Product (Constant 2) x)
    (Sum (Constant 1) (Product x (Sum (Constant 1)
      (Product x (Sum (Product x (Sum (Constant 1) x)) (Constant 1))))))) (Constant 2).
Definition execution_expression :=
  let x:=growth 3 (Input 0) (Input 1) in
  Product (Sum (Input 1) x) (Sum (head_expression x) (Constant 5)).
Definition execution_cap S K :=(K+S^(3^K))*(head_charge (S^(3^K))+5).

Lemma execution_expression_value S K P : value execution_expression (parameters S K P)=execution_cap S K.
Proof. reflexivity. Qed.

Theorem execution_cap_tower h seed S K : 5<=seed -> S<=tower h seed -> K<=tower h seed ->
  execution_cap S K<=tower (h+39) (seed+13).
Proof.
  intros HC HS HK.
  pose proof (expression_bound execution_expression h seed (parameters S K 0)) as H.
  assert (HV : forall i,parameters S K 0 i<=tower h seed).
  { intros [|[|[|i]]]; cbn [parameters]; lia. }
  specialize (H HV ltac:(change (5<=seed); exact HC)).
  change (execution_cap S K<=tower (h+39) (seed+13)) in H; exact H.
Qed.

Corollary execution_tower p n (t u : Term nat n) h seed S K : execute p t=Some u ->
  steps p<=K -> encodingSize t<=S -> 5<=seed -> S<=tower h seed -> K<=tower h seed ->
  snd (execute_costed p t)<=tower (h+39) (seed+13).
Proof.
  intros E HK HS HC HST HKT; eapply Nat.le_trans;
    [exact (execute_costed_uniform _ _ _ _ _ _ E HK HS)|apply execution_cap_tower; assumption].
Qed.

Definition trace_counter S K P :=(S^(2^K)+2)^K*(P+1).
Definition trace_cap S K P :=(K+1)*(2+5*S^(2^K)+2*trace_counter S K P)+1.
Definition trace_expression :=
  let m:=growth 2 (Input 0) (Input 1) in
  let c:=Product (Power (Sum m (Constant 2)) (Input 1)) (Sum (Input 2) (Constant 1)) in
  Sum (Product (Sum (Input 1) (Constant 1))
    (Sum (Sum (Constant 2) (Product (Constant 5) m)) (Product (Constant 2) c))) (Constant 1).

Lemma trace_expression_value S K P : value trace_expression (parameters S K P)=trace_cap S K P.
Proof. reflexivity. Qed.

Lemma trace_cap_dominates S K P : trace_counter S K P<=trace_cap S K P /\
  5*S^(2^K)+2*trace_counter S K P<=trace_cap S K P.
Proof. unfold trace_cap; split; nia. Qed.

Theorem trace_cap_tower h seed S K P : 5<=seed ->
  S<=tower h seed -> K<=tower h seed -> P<=tower h seed ->
  trace_cap S K P<=tower (h+27) (seed+9).
Proof.
  intros HC HS HK HP.
  pose proof (expression_bound trace_expression h seed (parameters S K P)) as H.
  assert (HV : forall i,parameters S K P i<=tower h seed).
  { intros [|[|[|i]]]; cbn [parameters]; lia. }
  specialize (H HV ltac:(change (5<=seed); exact HC)).
  change (trace_cap S K P<=tower (h+27) (seed+9)) in H; exact H.
Qed.

Theorem parallel_path_tower n k (t u : Term nat n) seed : path k t u ->
  nodes t<=seed -> k<=seed -> 5<=seed ->
  exists p,execute p t=Some u /\ steps p+1<=tower (k+30) (seed+10) /\
    code_size (encode p)<=tower (k+30) (seed+10).
Proof.
  intros H HS HK HC; destruct (parallel_path_walk _ _ _ _ H) as [j [HJ BJ]].
  destruct (walk_program _ _ _ _ HJ) as [p [EP [CP MP]]].
  assert (Hseed : seed<=tower k seed).
  { change (tower 0 seed<=tower k seed); apply tower_height_monotone; lia. }
  assert (HJ' : j<=tower (k+3) (seed+1)).
  { pose proof (tower_monotone k (nodes t) seed HS) as HN.
    destruct (shared_operations k seed k (tower k (nodes t)) ltac:(lia) HN) as [_ [HB _]].
    lia. }
  assert (HS' : nodes t<=tower (k+3) (seed+1)).
  { eapply Nat.le_trans; [exact HS|].
    change (tower 0 seed<=tower (k+3) (seed+1)).
    eapply Nat.le_trans with (m:=tower 0 (seed+1)); [apply tower_monotone; lia|apply tower_height_monotone; lia]. }
  pose proof (trace_cap_tower (k+3) (seed+1) (nodes t) j 0 ltac:(lia) HS' HJ' ltac:(lia)) as HB.
  replace (k+3+27) with (k+30) in HB by lia; replace (seed+1+9) with (seed+10) in HB by lia.
  destruct (trace_cap_dominates (nodes t) j 0) as [B1 B2].
  unfold trace_counter in B1,B2; rewrite Nat.mul_1_r in B1,B2.
  exists p; split; [exact EP|]; split; lia.
Qed.

End StandardWitnessEnvelopes.
Print Assumptions StandardWitnessEnvelopes.execution_expression_value.
Print Assumptions StandardWitnessEnvelopes.execution_cap_tower.
Print Assumptions StandardWitnessEnvelopes.execution_tower.
Print Assumptions StandardWitnessEnvelopes.trace_expression_value.
Print Assumptions StandardWitnessEnvelopes.trace_cap_dominates.
Print Assumptions StandardWitnessEnvelopes.trace_cap_tower.
Print Assumptions StandardWitnessEnvelopes.parallel_path_tower.
