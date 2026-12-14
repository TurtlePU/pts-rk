(** Elementary size bounds for weak readback scripts with erased proof fields
    pruned. Pruning preserves readback, not original strong acceptance. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationCertificates
  PositiveNormalizationSerialization PositiveNormalizationEvaluation PositiveNormalizationReadback
  StandardReadback.

Module ReadbackScriptBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationEvaluation.PositiveNormalizationEvaluation
  PositiveNormalizationReadback.PositiveNormalizationReadback StandardReadback.StandardReadback.

Fixpoint trim_step w := match w with
  | WBeta _ _=>WBeta (NAtomic ASort) (NAtomic ASort)
  | WFunction q=>WFunction (trim_step q) end.
Fixpoint trim d := match d with
  | NAtomic a=>NAtomic (trim_atomic a)
  | NLambda a b=>NLambda (trim a) (trim b)
  | NExpand w q=>NExpand (trim_step w) (trim q) end
with trim_atomic a := match a with
  | ASort=>ASort | AVar=>AVar
  | AProduct a b=>AProduct (trim a) (trim b)
  | AApplication f u=>AApplication (trim_atomic f) (trim u) end.

Lemma trim_target w : forall n (t : Term nat n), witness_target t (trim_step w)=witness_target t w.
Proof.
  induction w as [da du|w IH]; intros n t; destruct t; try reflexivity; cbn [trim_step witness_target]; now rewrite IH.
Qed.

Theorem trim_readback :
  (forall d n (t : Term nat n), readN t (trim d)=readN t d /\ expansions (trim d)=expansions d) /\
  (forall a n (t : Term nat n), readA t (trim_atomic a)=readA t a /\ atomic_expansions (trim_atomic a)=atomic_expansions a) /\
  (forall w : WCert, True).
Proof.
  apply certificates_induction.
  - intros a IH n t; apply IH.
  - intros a IHA b IHB n t; destruct t; cbn [trim readN expansions];
      rewrite ?(proj2 (IHA 0 (𝓤 0))),?(proj2 (IHB 0 (𝓤 0))); try (split; reflexivity).
    destruct (IHA _ t1) as [EA CA],(IHB _ t2) as [EB CB]; now rewrite EA,EB.
  - intros w _ q IH n t; cbn [trim readN expansions]; rewrite trim_target.
    split; [destruct (witness_target t w) as [u|]; [apply IH | reflexivity] | now rewrite (proj2 (IH _ t))].
  - intros; split; reflexivity.
  - intros; split; reflexivity.
  - intros a IHA b IHB n t; destruct t; cbn [trim_atomic readA atomic_expansions];
      rewrite ?(proj2 (IHA 0 (𝓤 0))),?(proj2 (IHB 0 (𝓤 0))); try (split; reflexivity).
    destruct (IHA _ t1) as [EA CA],(IHB _ t2) as [EB CB]; now rewrite EA,EB.
  - intros f IHF u IHU n t; destruct t; cbn [trim_atomic readA atomic_expansions];
      rewrite ?(proj2 (IHF 0 (𝓤 0))),?(proj2 (IHU 0 (𝓤 0))); try (split; reflexivity).
    destruct (IHF _ t1) as [EF CF],(IHU _ t2) as [EU CU]; now rewrite EF,EU.
  - intros; exact I.
  - intros; exact I.
Qed.

Lemma one_step_nodes n (t u : Term nat n) : step nat n t u -> nodes u<=nodes t^2.
Proof.
  intro H; induction H; cbn [nodes Nat.pow] in *; try nia.
  pose proof (nodes_subst f t); cbn [Nat.pow]; nia.
Qed.

Lemma witness_trim_size w : forall n (t u : Term nat n), witness_target t w=Some u ->
  code_size (encodeW (trim_step w))<=3*nodes t.
Proof.
  induction w as [a b|w IH]; intros n t u E; destruct t; try discriminate.
  - destruct t1; try discriminate; cbn [trim_step encodeW encodeN encodeA code_size nodes];
      pose proof (nodes_positive t1_1); pose proof (nodes_positive t1_2); pose proof (nodes_positive t2); lia.
  - cbn [witness_target] in E; destruct (witness_target t1 w) as [v|] eqn:EV; try discriminate.
    pose proof (IH _ _ _ EV); cbn [trim_step encodeW code_size nodes]; lia.
Qed.

Lemma power_sum a b e : 1<=e -> a^e+b^e<=(a+b)^e.
Proof.
  destruct e as [|e]; intro H; [lia |].
  pose proof (Nat.pow_le_mono_l a (a+b) e ltac:(lia)).
  pose proof (Nat.pow_le_mono_l b (a+b) e ltac:(lia)).
  repeat rewrite Nat.pow_succ_r'; nia.
Qed.

Definition cap size k := (8*size)^(3^k).

Lemma cap_mono size small large : small<=large -> cap size small<=cap size large.
Proof.
  intro H; destruct size as [|size]; unfold cap.
  - rewrite !Nat.mul_0_r,!Nat.pow_0_l; try reflexivity; apply Nat.pow_nonzero; lia.
  - apply Nat.pow_le_mono_r; [lia | apply Nat.pow_le_mono_r; lia].
Qed.

Lemma cap_binary a b k l x y :
  x<=cap a k -> y<=cap b l -> 5+x+y<=cap (S (a+b)) (k+l).
Proof.
  intros HX HY; pose proof (cap_mono a k (k+l) ltac:(lia)) as HK.
  pose proof (cap_mono b l (k+l) ltac:(lia)) as HL.
  assert (E : 1<=3^(k+l)) by (pose proof (Nat.pow_nonzero 3 (k+l) ltac:(lia)); lia).
  pose proof (power_sum (8*a) (8*b) (3^(k+l)) E) as H1.
  pose proof (power_sum 8 (8*a+8*b) (3^(k+l)) E) as H2.
  assert (H8 : 8<=8^(3^(k+l))) by (replace 8 with (8^1) at 1 by reflexivity; apply Nat.pow_le_mono_r; lia).
  unfold cap in *; replace (8*S (a+b)) with (8+(8*a+8*b)) by lia; lia.
Qed.

Lemma cap_expansion a b k w x : 1<=a -> b<=a^2 -> w<=3*a -> x<=cap b k ->
  3+w+x<=cap a (S k).
Proof.
  intros HA HB HW HX; unfold cap in *.
  assert (B : 2<=8*a) by lia.
  assert (E : 1<=3^k) by (pose proof (Nat.pow_nonzero 3 k ltac:(lia)); lia).
  assert (HM : 8*b<=(8*a)^2) by (cbn [Nat.pow] in *; nia).
  pose proof (Nat.pow_le_mono_l _ _ (3^k) HM) as HP.
  rewrite <- Nat.pow_mul_r in HP.
  assert (HBase : 8*a<=(8*a)^(2*3^k)).
  { replace (8*a) with ((8*a)^1) at 1 by apply Nat.pow_1_r; apply Nat.pow_le_mono_r; lia. }
  assert (HFactor : 2<=(8*a)^(3^k)).
  { eapply Nat.le_trans; [exact B | replace (8*a) with ((8*a)^1) at 1 by apply Nat.pow_1_r;
      apply Nat.pow_le_mono_r; lia]. }
  replace (3^(S k)) with (2*3^k+3^k) by (rewrite Nat.pow_succ_r'; lia).
  rewrite Nat.pow_add_r; nia.
Qed.

Theorem trimmed_size :
  (forall d n (t u : Term nat n), readN t d=Some u -> code_size (encodeN (trim d))<=cap (nodes t) (expansions d)) /\
  (forall a n (t u : Term nat n), readA t a=Some u -> code_size (encodeA (trim_atomic a))+2<=cap (nodes t) (atomic_expansions a)) /\
  (forall w : WCert, True).
Proof.
  apply certificates_induction.
  - intros a IH n t u E; pose proof (IH _ _ _ E); cbn [trim encodeN code_size expansions]; lia.
  - intros a IHA b IHB n t u E; destruct t; try discriminate; cbn [readN] in E.
    destruct (readN t1 a) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 b) as [B|] eqn:EB; try discriminate.
    pose proof (cap_binary _ _ _ _ _ _ (IHA _ _ _ EA) (IHB _ _ _ EB)).
    cbn [trim encodeN code_size expansions nodes]; lia.
  - intros w _ q IH n t u E; cbn [readN] in E.
    destruct (witness_target t w) as [v|] eqn:EV; try discriminate.
    pose proof (witness_trim_size _ _ _ _ EV) as HW.
    pose proof (one_step_nodes _ _ _ (RkEval.head_step_sound _ _ (witness_target_head_step _ _ _ _ EV))) as HB.
    pose proof (cap_expansion _ _ _ _ _ (nodes_positive t) HB HW (IH _ _ _ E)).
    cbn [trim encodeN code_size expansions]; lia.
  - intros n t u E; destruct t; try discriminate; change (3<=8); lia.
  - intros n t u E; destruct t; try discriminate; change (3<=8); lia.
  - intros a IHA b IHB n t u E; destruct t; try discriminate; cbn [readA] in E.
    destruct (readN t1 a) as [A|] eqn:EA; try discriminate.
    destruct (readN t2 b) as [B|] eqn:EB; try discriminate.
    pose proof (cap_binary _ _ _ _ _ _ (IHA _ _ _ EA) (IHB _ _ _ EB)).
    cbn [trim_atomic encodeA code_size atomic_expansions nodes]; lia.
  - intros f IHF u IHU n t v E; destruct t; try discriminate; cbn [readA] in E.
    destruct (readA t1 f) as [F|] eqn:EF; try discriminate.
    destruct (readN t2 u) as [U|] eqn:EU; try discriminate.
    pose proof (cap_binary _ _ _ _ _ _ (IHF _ _ _ EF) (IHU _ _ _ EU)).
    cbn [trim_atomic encodeA code_size atomic_expansions nodes]; lia.
  - intros; exact I.
  - intros; exact I.
Qed.

End ReadbackScriptBounds.
Print Assumptions ReadbackScriptBounds.trim_readback.
Print Assumptions ReadbackScriptBounds.trimmed_size.
