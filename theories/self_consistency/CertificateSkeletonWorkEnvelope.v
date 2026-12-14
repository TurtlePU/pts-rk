(** A common raw envelope for transport's actual output and work. The local
    polynomial includes endpoint substitution and the instrumented packets. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import CertificateWorkEnvelope
  CertificateSkeletonPacketCost CertificateSkeletonEndpointCost.

Module CertificateSkeletonWorkEnvelope.
Import CertificateSkeletonPacketCost.CertificateSkeletonPacketCost
  CertificateSkeletonEndpointCost.CertificateSkeletonEndpointCost.

Lemma packet_work_mono M N : M<=N -> packet_work M<=packet_work N.
Proof.
  intro H; unfold packet_work,packet_mass,CertificateWorkEnvelope.worker_work,CertificateWorkEnvelope.worker_base.
  apply Nat.add_le_mono; [apply Nat.add_le_mono; [lia|]|].
  - apply Nat.mul_le_mono_l,Nat.pow_le_mono_l; lia.
  - apply Nat.pow_le_mono_l; lia.
Qed.
Definition advance X := 128*(X+1)^4+8*(4+subst_charge X)*(X+1)+packet_work (8*(X+1)).
Lemma advance_inflation X : X+1<=advance X.
Proof. unfold advance; cbn [Nat.pow]; nia. Qed.
Lemma advance_mono X Y : X<=Y -> advance X<=advance Y.
Proof.
  intro H; unfold advance; apply Nat.add_le_mono; [apply Nat.add_le_mono|].
  - apply Nat.mul_le_mono_l,Nat.pow_le_mono_l; lia.
  - apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l; pose proof (subst_charge_mono _ _ H); lia|lia].
  - apply packet_work_mono; lia.
Qed.
Fixpoint envelope k C := match k with 0=>C|S k=>advance (envelope k C) end.
Lemma envelope_inflation k C : C<=envelope k C.
Proof. induction k; cbn [envelope]; [lia|]; pose proof (advance_inflation (envelope k C)); lia. Qed.
Lemma envelope_step k C : envelope k C<=envelope (S k) C.
Proof. cbn [envelope]; pose proof (advance_inflation (envelope k C)); lia. Qed.
Lemma envelope_mono k l C : k<=l -> envelope k C<=envelope l C.
Proof. intro H; induction H; [lia|eapply Nat.le_trans; [exact IHle|apply envelope_step]]. Qed.
Lemma envelope_base k C D : C<=D -> envelope k C<=envelope k D.
Proof. intro H; induction k; cbn [envelope]; [exact H|apply advance_mono,IHk]. Qed.
Lemma envelope_add k l C : envelope (k+l) C=envelope k (envelope l C).
Proof. induction k; cbn [Nat.add envelope]; congruence. Qed.

(** Named allowances keep proof arithmetic independent of the worker syntax. *)
Definition local_work X := 32+8*X+4*(4+subst_charge X)*X+4*subst_charge X+packet_work (8*(X+1)).
Lemma local_work_bound X : local_work X<=advance X.
Proof. unfold local_work,advance; cbn [Nat.pow]; nia. Qed.
Lemma local_mass_bound X : 1+12*X+4*X^2+X*(8*X+4+(X+1)*X)<=advance X.
Proof. unfold advance; cbn [Nat.pow]; nia. Qed.

End CertificateSkeletonWorkEnvelope.
Print Assumptions CertificateSkeletonWorkEnvelope.advance_mono.
Print Assumptions CertificateSkeletonWorkEnvelope.envelope_add.
Print Assumptions CertificateSkeletonWorkEnvelope.local_work_bound.
