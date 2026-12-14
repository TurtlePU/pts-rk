(** Repeatedly map a supplied readback path by greedy development. Each
    resulting node is bounded from the corresponding original node. The
    number of edges in the supplied path contributes no tower levels. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds Greedy.
From PTSrk.SelfConsistency Require Import WorkerBodySuperdevelopment CertificateConversionBounds.

Module WorkerBodySuperdevelopmentBounds.
Import WorkerBodySuperdevelopment.WorkerBodySuperdevelopment.
Theorem sweep_nodes n (t u : Term nat n) : sweep n t u -> nodes u <= 2^(nodes t).
Proof.
  intro H;induction H;cbn [nodes] in *.
  - apply CertificateConversionBounds.le_power_two.
  - pose proof (exponential_join _ _ (nodes_positive A) (nodes_positive B));lia.
  - pose proof (exponential_join _ _ (nodes_positive A) (nodes_positive b));lia.
  - pose proof (exponential_join _ _ (nodes_positive f) (nodes_positive x));lia.
  - eapply Nat.le_trans;[apply nodes_subst|].
    rewrite Nat.pow_succ_r',Nat.pow_add_r;nia.
Qed.
Inductive path {n} (M:nat) : nat -> Term nat n -> Term nat n -> Prop :=
| stop t : nodes t<=M -> path M 0 t t
| more k t u v : nodes t<=M -> sweep n t u -> path M k u v -> path M (S k) t v.
Lemma weaken n M N k (t u : Term nat n) : M<=N -> path M k t u -> path N k t u.
Proof. intros B H;induction H;econstructor;eauto with arith. Qed.
Lemma map_greedy n M k (t u : Term nat n) : path M k t u -> path (2^M) k (greedy t) (greedy u).
Proof.
  intro H;induction H.
  - apply stop. eapply Nat.le_trans;[apply greedy_size|apply Nat.pow_le_mono_r;lia].
  - eapply more;[eapply Nat.le_trans;[apply greedy_size|apply Nat.pow_le_mono_r;lia]|apply monotone;exact H0|exact IHpath].
Qed.
Theorem map_rounds n M r k (t u : Term nat n) :
  path M k t u -> path (tower r M) k (rounds r t) (rounds r u).
Proof.
  revert M t u;induction r;intros M t u H;[exact H|].
  rewrite <-CertificateConversionBounds.tower_step;apply IHr,map_greedy,H.
Qed.
End WorkerBodySuperdevelopmentBounds.
Print Assumptions WorkerBodySuperdevelopmentBounds.sweep_nodes.
Print Assumptions WorkerBodySuperdevelopmentBounds.map_rounds.
