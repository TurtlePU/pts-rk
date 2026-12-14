(** Rank bounds for the actual packet operations and selected classifiers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Rank Literals.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateEqualityOperations CertificatePackets
  CertificatePacketMass CertificateRankBounds.
Import ListNotations.

Module CertificatePacketRanks.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateRankBounds.CertificateRankBounds.

Lemma subject_rank n (p : Certificate n) : maxRankLiteral (subject p) <= certificate_rank p.
Proof. destruct p; cbn [subject certificate_rank maximum fold_right maxRankLiteral];lia. Qed.
Lemma packet_subject_rank n G t A (p : @CertificateFor n G t A) :
  maxRankLiteral t <= certificate_rank (raw p).
Proof.
  pose proof (subject_rank _ (raw p)) as H.
  destruct (raw_checked p) as [_ [E _]]; rewrite E in H; exact H.
Qed.

Lemma substitution_packet_rank n G A t T u
  (p : @CertificateFor (S n) (G & A) t T) (q : CertificateFor G u A) R :
  context_rank G <= R -> certificate_rank (raw p) <= R -> certificate_rank (raw q) <= R ->
  certificate_rank (raw (substitution_certificate p q)) <= R.
Proof.
  intros HG HP HQ; pose proof (packet_subject_rank _ _ _ _ q) as HU.
  cbn [substitution_certificate raw]; apply certificate_replace_rank; [exact HP| |].
  - intro i; dependent elimination i as [fzero|fsucc j];cbn [fin_match maxRankLiteral];lia.
  - intro i; dependent elimination i as [fzero|fsucc j];cbn [fin_match]; [exact HQ|].
    change (maxRankLiteral (G !! j) <= R); pose proof (lookup_rank _ G j);lia.
Qed.

Lemma binder_packet_rank n G A A' a t T
  (pA : @CertificateFor n G A (𝓤 a)) e (HE : witnessed e A A')
  (p : CertificateFor (G & A) t T) R :
  context_rank G <= R -> a <= R -> certificate_rank (raw pA) <= R ->
  equality_rank e <= R -> certificate_rank (raw p) <= R ->
  certificate_rank (raw (binder_certificate pA e HE p)) <= R.
Proof.
  intros HG Ha HA He HP.
  pose proof (packet_subject_rank _ _ _ _ pA) as HRA.
  pose proof (equality_endpoint_ranks _ e) as [_ HRA']; rewrite (proj2 (proj2 HE)) in HRA'.
  cbn [binder_certificate raw]; apply certificate_replace_rank; [exact HP|intro i;cbn;lia|].
  intro i; dependent elimination i as [fzero|fsucc j].
  - cbn [fin_match conversion_certificate variable_certificate weaken_packet raw certificate_rank maximum fold_right].
    rewrite certificate_rename_rank,equality_rename_rank.
    cbn [equality_rank maxRankLiteral index ctx_top ctx_pred fin_match];
      unfold shift; rewrite !literal_rename;cbn [maxRankLiteral];lia.
  - change (maxRankLiteral ((G & A') !! fsucc j) <= R).
    pose proof (lookup_rank _ (G & A') (fsucc j)); cbn [context_rank] in H;lia.
Qed.

Definition parts_rank {n G A B} (parts : @ProductParts n G A B) :=
  maximum [projT1 parts;projT1 (projT2 parts);
    certificate_rank (raw (fst (projT2 (projT2 parts))));
    certificate_rank (raw (snd (projT2 (projT2 parts))))].
Lemma extract_product_rank n (p : Certificate n) : forall G A B HP ES,
  parts_rank (extract_product p G A B HP ES) <= certificate_rank p.
Proof.
  induction p as [n k|n i T|n T U a b p IHp q IHq|n T t U a p IHp q IHq|
    n t u T U p IHp q IHq|n t T U a p IHp q IHq e];
    intros G A B HP ES; cbn [subject] in ES; try discriminate.
  - injection ES as ET EU; subst T U.
    replace ES with (@eq_refl _ (Π A B)) by apply CertificatePacketMass.term_equality_unique.
    cbn [extract_product]; rewrite !CertificatePacketMass.term_transport_identity.
    unfold parts_rank.
    repeat first [progress cbn [raw fst snd projT1 projT2 certificate_rank maximum fold_right eq_rect_r eq_sym f_equal] |
      match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end].
    lia.
  - cbn [extract_product].
    repeat first [progress cbn [raw fst snd projT1 projT2] |
      match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end].
    eapply Nat.le_trans; [apply IHp|cbn [certificate_rank maximum fold_right];lia].
Qed.
Theorem product_parts_rank n G A B T (p : @CertificateFor n G (Π A B) T) :
  parts_rank (product_parts p) <= certificate_rank (raw p).
Proof. apply extract_product_rank. Qed.

End CertificatePacketRanks.
Print Assumptions CertificatePacketRanks.binder_packet_rank.
Print Assumptions CertificatePacketRanks.product_parts_rank.
