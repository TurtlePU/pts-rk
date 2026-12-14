(** An elementary mass bound for the actual classifier worker. The exponent
    depends on the input typing-tree height; no iterated-tower bound is used
    for a single reconstruction. Literal numeric fields are measured elsewhere. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificatePackets CertificateClassifier
  CertificateClassifierErasure CertificateClassifierBounds CertificateMass.

Module CertificateClassifierMass.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificatePackets.CertificatePackets
  CertificateClassifier.CertificateClassifier
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateMass.CertificateMass.

Definition envelope M h := (2*M+4)^(3^h).

Lemma envelope_base M h : 2*M+4 <= envelope M h.
Proof.
  unfold envelope; replace (2*M+4) with ((2*M+4)^1) at 1 by (cbn; lia).
  apply Nat.pow_le_mono_r; [lia | pose proof (Nat.pow_nonzero 3 h ltac:(lia)); lia].
Qed.

Lemma envelope_mono M h k : h <= k -> envelope M h <= envelope M k.
Proof. intro H; unfold envelope; apply Nat.pow_le_mono_r; [lia |].
  apply Nat.pow_le_mono_r; lia. Qed.

Lemma envelope_succ M h : envelope M (S h) = envelope M h ^ 3.
Proof.
  unfold envelope; rewrite Nat.pow_succ_r' by lia.
  rewrite (Nat.mul_comm 3 (3^h)); apply Nat.pow_mul_r.
Qed.

Lemma parts_mass n (p : Certificate n) :
  certificate_mass (snd (snd (snd (parts p)))) <= certificate_mass p.
Proof. induction p; cbn [parts snd certificate_mass] in *; lia. Qed.

Lemma extend_mass n H a (p : Certificate n) M :
  certificate_mass p <= M -> (forall i, certificate_mass (snd (H i)) <= M) ->
  forall i, certificate_mass (snd (extend H a p i)) <= M.
Proof.
  intros HP HH i; dependent elimination i as [fzero | fsucc j];
    cbn [extend fin_match snd]; rewrite certificate_rename_mass; auto.
Qed.

Theorem execute_mass n (p : Certificate n) : forall G H M,
  certificate_mass p + context_mass G <= M ->
  (forall i, certificate_mass (snd (H i)) <= M) ->
  certificate_mass (snd (execute p G H)) <= envelope M (height p).
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H M HP HH.
  - cbn [execute snd certificate_mass height]; pose proof (envelope_base M 0); lia.
  - cbn [execute snd height]; specialize (HH i); pose proof (envelope_base M 0); lia.
  - cbn [execute snd certificate_mass height]; pose proof (envelope_base M (S (Nat.max (height p) (height q)))); lia.
  - cbn [certificate_mass] in HP.
    assert (HQ : certificate_mass q + context_mass (G & A) <= M)
      by (cbn [context_mass]; lia).
    assert (HPM : certificate_mass p <= M) by lia.
    pose proof (IHq (G & A) (extend H a p) M HQ (extend_mass _ _ _ _ _ HPM HH)) as HB.
    cbn [execute height]; destruct (execute q (G & A) (extend H a p)) as [b P]; cbn [snd] in HB.
    cbn [snd certificate_mass]; rewrite envelope_succ.
    pose proof (envelope_mono M (height q) (Nat.max (height p) (height q)) ltac:(lia)) as HM.
    pose proof (envelope_base M (Nat.max (height p) (height q))) as HF.
    remember (envelope M (Nat.max (height p) (height q))) as F.
    cbn [Nat.pow]; nia.
  - cbn [certificate_mass] in HP.
    assert (HPM : certificate_mass p + context_mass G <= M) by lia.
    pose proof (IHp G H M HPM HH) as HB.
    pose proof (parts_mass _ (snd (execute p G H))) as HC.
    cbn [execute height]; destruct (parts (snd (execute p G H))) as [a [b [PA PB]]]; cbn [snd] in HC.
    cbn [snd]; eapply Nat.le_trans.
    + apply certificate_replace_mass with (K := M+1) (Q := M+1); [lia | |].
      * intro i; dependent elimination i as [fzero | fsucc j]; cbn [fin_match nodes]; lia.
      * intro i; dependent elimination i as [fzero | fsucc j].
        -- cbn [fin_match]; lia.
        -- change (S (nodes (G !! j)) <= M+1).
           pose proof (lookup_nodes _ G j); lia.
    + rewrite envelope_succ.
      pose proof (envelope_mono M (height p) (Nat.max (height p) (height q)) ltac:(lia)) as HM.
      pose proof (envelope_base M (Nat.max (height p) (height q))) as HF.
      remember (envelope M (Nat.max (height p) (height q))) as F.
      assert (HX : certificate_mass PB <= F) by lia.
      assert (HI : M+1+2+(M+1)*certificate_mass PB <= F*F) by nia.
      cbn [Nat.pow]; rewrite Nat.mul_1_r.
      apply Nat.mul_le_mono; assumption.
  - cbn [execute snd height]; cbn [certificate_mass] in HP.
    pose proof (envelope_base M (S (Nat.max (height p) (height q)))); lia.
Qed.

Corollary reconstruct_mass n (p : Certificate n) G H HC M :
  certificate_mass p + context_mass G <= M ->
  (forall i, certificate_mass (snd (environment H i)) <= M) ->
  certificate_mass (snd (output (reconstruct p G H HC))) <= envelope M (height p).
Proof. rewrite reconstruct_erases; apply execute_mass. Qed.

End CertificateClassifierMass.
Print Assumptions CertificateClassifierMass.execute_mass.
Print Assumptions CertificateClassifierMass.reconstruct_mass.
