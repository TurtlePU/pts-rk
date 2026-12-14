(** Work is elementary when beta bodies lie in a finite normal-form carrier.
    This is a bound on actual form-worker calls, independent of all generated
    readback certificates. Carrier membership is not inferred from typing. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NormalFormWorkerWork
 PositiveNormalizationSubstitutionOutput.
Module NormalFormWorkCarrier.
Import NormalFormWorkerWork.NormalFormWorkerWork
 PositiveNormalizationSubstitutionOutput.PositiveNormalizationSubstitutionOutput.

Inductive replacement_bodies V : forall r k n t sigma v w,
 ReplaceWork r k n t sigma v w -> Prop :=
| bodies_sort : forall r k n i sigma,
 replacement_bodies V _ _ _ _ _ _ _ (replace_sort r k n i sigma)
| bodies_variable : forall r k n i sigma,
 replacement_bodies V _ _ _ _ _ _ _ (replace_variable r k n i sigma)
| bodies_product : forall r k n A B sigma x y a b HA HB,
 replacement_bodies V _ _ _ _ _ _ _ HA -> replacement_bodies V _ _ _ _ _ _ _ HB ->
 replacement_bodies V _ _ _ _ _ _ _ (replace_product r k n A B sigma x y a b HA HB)
| bodies_lambda : forall r k n A B sigma x y a b HA HB,
 replacement_bodies V _ _ _ _ _ _ _ HA -> replacement_bodies V _ _ _ _ _ _ _ HB ->
 replacement_bodies V _ _ _ _ _ _ _ (replace_lambda r k n A B sigma x y a b HA HB)
| bodies_application : forall r k n f u sigma x y v a b c HF HU HV,
 replacement_bodies V _ _ _ _ _ _ _ HF -> replacement_bodies V _ _ _ _ _ _ _ HU ->
 application_bodies V _ _ _ _ _ _ HV ->
 replacement_bodies V _ _ _ _ _ _ _ (replace_application r k n f u sigma x y v a b c HF HU HV)
with application_bodies V : forall r n f u v w, ApplyWork r n f u v w -> Prop :=
| bodies_neutral : forall r n f u HF,
 application_bodies V _ _ _ _ _ _ (apply_neutral r n f u HF)
| bodies_beta : forall r n A b u v w H,
 nodes b<=V -> replacement_bodies V _ _ _ _ _ _ _ H ->
 application_bodies V _ _ _ _ _ _ (apply_beta r n A b u v w H).
Scheme replacement_bodies_ind' := Induction for replacement_bodies Sort Prop
with application_bodies_ind' := Induction for application_bodies Sort Prop.
Combined Scheme bodies_ind from replacement_bodies_ind', application_bodies_ind'.

Definition replacement_phase V r k (t:Term nat k):=r*(V+2)+nodes t+1.
Definition application_phase V r:=r*(V+2)+1.
Definition ceiling V:=4^(V*(V+2)+V+1).

Lemma power_below a p u : a<p -> u<=4^a -> u<=4^(p-1).
Proof. intros HA HU;eapply Nat.le_trans;[exact HU|];apply Nat.pow_le_mono_r;lia. Qed.
Lemma branching p a b c : 0<p -> a<=4^(p-1) -> b<=4^(p-1) -> c<=4^(p-1) ->
 1+a+b+c<=4^p.
Proof.
 intros HP HA HB HC;destruct p;[lia|];replace (S p-1) with p in * by lia.
 rewrite Nat.pow_succ_r';pose proof (power_positive 4 p ltac:(lia));nia.
Qed.

Theorem bounded_work V :
 (forall r k n t sigma v w (H:ReplaceWork r k n t sigma v w),
   replacement_bodies V _ _ _ _ _ _ _ H -> w<=4^(replacement_phase V r k t)) /\
 (forall r n f u v w (H:ApplyWork r n f u v w),
   application_bodies V _ _ _ _ _ _ H -> w<=4^(application_phase V r)).
Proof.
 apply bodies_ind.
 - intros;apply power_positive;lia.
 - intros;apply power_positive;lia.
 - intros r k n A B sigma x y a b HA HB CA IA CB IB.
   replace (S(a+b)) with (1+a+b+0) by lia;apply branching.
   + unfold replacement_phase;lia.
   + eapply power_below;[|exact IA];unfold replacement_phase;cbn [nodes];lia.
   + eapply power_below;[|exact IB];unfold replacement_phase;cbn [nodes];lia.
   + lia.
 - intros r k n A B sigma x y a b HA HB CA IA CB IB.
   replace (S(a+b)) with (1+a+b+0) by lia;apply branching.
   + unfold replacement_phase;lia.
   + eapply power_below;[|exact IA];unfold replacement_phase;cbn [nodes];lia.
   + eapply power_below;[|exact IB];unfold replacement_phase;cbn [nodes];lia.
   + lia.
 - intros r k n f u sigma x y v a b c HF HU HV CF IF CU IU CV IV.
   replace (S(a+b+c)) with (1+a+b+c) by lia;apply branching.
   + unfold replacement_phase;lia.
   + eapply power_below;[|exact IF];unfold replacement_phase;cbn [nodes];lia.
   + eapply power_below;[|exact IU];unfold replacement_phase;cbn [nodes];lia.
   + eapply power_below;[|exact IV];unfold replacement_phase,application_phase;cbn [nodes];lia.
 - intros;apply power_positive;lia.
 - intros r n A b u v w H CB CH IH.
   replace (S w) with (1+w+0+0) by lia;apply branching.
   + unfold application_phase;lia.
   + eapply power_below;[|exact IH];unfold replacement_phase,application_phase;nia.
   + lia.
   + lia.
Qed.

Theorem replacement_ceiling V r k n t sigma v w (H:ReplaceWork r k n t sigma v w):
 r<=V -> nodes t<=V -> replacement_bodies V _ _ _ _ _ _ _ H -> w<=ceiling V.
Proof.
 intros HR HT HB;eapply Nat.le_trans;[exact (proj1 (bounded_work V) _ _ _ _ _ _ _ H HB)|].
 apply Nat.pow_le_mono_r;unfold replacement_phase;nia.
Qed.
Theorem application_ceiling V r n f u v w (H:ApplyWork r n f u v w):
 r<=V -> application_bodies V _ _ _ _ _ _ H -> w<=ceiling V.
Proof.
 intros HR HB;eapply Nat.le_trans;[exact (proj2 (bounded_work V) _ _ _ _ _ _ H HB)|].
 apply Nat.pow_le_mono_r;unfold application_phase;nia.
Qed.
End NormalFormWorkCarrier.
