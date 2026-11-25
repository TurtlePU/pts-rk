(** Equality-independent typing-structure bounds for the ACTUAL packet
    constructors. Conversion evidence stays present in original certificates. *)
From Stdlib Require Import Arith.PeanoNat Logic.Eqdep_dec Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateEqualityOperations CertificatePackets CertificateMass CertificateStructureMass CertificatePacketMass CertificateBetaTransport.

Module CertificateStructurePackets.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateMass.CertificateMass
  CertificateStructureMass.CertificateStructureMass
  CertificateBetaTransport.CertificateBetaTransport.

Lemma subject_mass n (p : Certificate n) : nodes (subject p) <= structure_mass p.
Proof. destruct p; cbn [subject nodes structure_mass]; lia. Qed.
Lemma typed_subject_mass n G t A (p : @CertificateFor n G t A) : nodes t <= structure_mass (raw p).
Proof.
  pose proof (subject_mass _ (raw p)) as H.
  destruct (raw_checked p) as [_ [E _]]; rewrite E in H; exact H.
Qed.

Lemma substitution_packet_mass n G A t T u
  (p : @CertificateFor (S n) (G & A) t T) (q : CertificateFor G u A) :
  structure_mass (raw (substitution_certificate p q)) <=
    structure_mass (raw p) *
      (structure_mass (raw q) + context_mass G + 3 + (S (nodes u)) * structure_mass (raw p)).
Proof.
  cbn [substitution_certificate raw].
  replace (structure_mass (raw q) + context_mass G + 3)
    with ((structure_mass (raw q) + context_mass G + 1) + 2) by lia.
  apply structure_replace.
  - lia.
  - intro i; dependent elimination i as [fzero | fsucc j]; cbn [fin_match nodes]; lia.
  - intro i; dependent elimination i as [fzero | fsucc j].
    + cbn [fin_match]; lia.
    + change (S (nodes (G !! j)) <= structure_mass (raw q) + context_mass G + 1).
      pose proof (lookup_nodes _ G j); lia.
Qed.

Lemma binder_packet_mass n G A A' a t T
  (pA : @CertificateFor n G A (𝓤 a)) e (HE : witnessed e A A')
  (p : CertificateFor (G & A) t T) :
  structure_mass (raw (binder_certificate pA e HE p)) <=
    structure_mass (raw p) *
      (context_mass G + 3 * nodes A + 3 * nodes A' + structure_mass (raw pA) +
       12 + structure_mass (raw p)).
Proof.
  cbn [binder_certificate raw].
  eapply Nat.le_trans with (m := structure_mass (raw p) *
    ((context_mass G + 3*nodes A + 3*nodes A' + structure_mass (raw pA) + 10)
      + 2 + 1 * structure_mass (raw p))).
  - apply structure_replace; [lia|intro i; reflexivity|].
    intro i; dependent elimination i as [fzero | fsucc j].
    + cbn [fin_match conversion_certificate variable_certificate weaken_packet raw structure_mass].
      rewrite structure_rename.
      cbn [nodes]; cbn [index ctx_top ctx_pred fin_match];
        unfold shift; rewrite !nodes_rename; cbn [nodes]; nia.
    + change (S (nodes ((G & A') !! fsucc j)) <=
        context_mass G + 3*nodes A + 3*nodes A' + structure_mass (raw pA) + 10).
      pose proof (lookup_nodes _ (G & A') (fsucc j)); cbn [context_mass] in H; lia.
  - lia.
Qed.

Lemma extract_product_mass n (p : Certificate n) : forall G A B HP ES,
  let parts := extract_product p G A B HP ES in
  structure_mass (raw (fst (projT2 (projT2 parts)))) +
  structure_mass (raw (snd (projT2 (projT2 parts)))) <= structure_mass p.
Proof.
  induction p as [n k|n i T|n T U a b p IHp q IHq|n T t U a p IHp q IHq|
    n t u T U p IHp q IHq|n t T U a p IHp q IHq e];
    intros G A B HP ES; cbn [subject] in ES; try discriminate.
  - injection ES as ET EU; subst T U.
    replace ES with (@eq_refl _ (Π A B)) by apply CertificatePacketMass.term_equality_unique.
    cbn [extract_product]; rewrite !CertificatePacketMass.term_transport_identity.
    repeat first [progress cbn [raw fst snd projT1 projT2 structure_mass eq_rect_r eq_sym f_equal] |
      match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end].
    lia.
  - cbn [extract_product].
    repeat first [progress cbn [raw fst snd projT1 projT2] |
      match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end].
    eapply Nat.le_trans; [apply IHp|cbn [structure_mass]; lia].
Qed.

Theorem product_parts_mass n G A B T (p : @CertificateFor n G (Π A B) T) :
  let parts := product_parts p in
  structure_mass (raw (fst (projT2 (projT2 parts)))) +
  structure_mass (raw (snd (projT2 (projT2 parts)))) <= structure_mass (raw p).
Proof. apply extract_product_mass. Qed.

Lemma type_mass n (p : Certificate n) : nodes (type p) <= structure_mass p ^ 2.
Proof.
  destruct p; cbn [type nodes structure_mass]; try (cbn [Nat.pow]; nia).
  eapply Nat.le_trans; [apply nodes_subst |]; cbn [Nat.pow]; nia.
Qed.

Lemma typed_fields n G t A (p : @CertificateFor n G t A) M :
  structure_mass (raw p) <= M -> nodes t <= M /\ nodes A <= M^2.
Proof.
  intro HM; split.
  - eapply Nat.le_trans; [apply typed_subject_mass | exact HM].
  - pose proof (type_mass _ (raw p)) as H.
    rewrite (proj2 (proj2 (raw_checked p))) in H.
    eapply Nat.le_trans; [exact H | apply Nat.pow_le_mono_l; exact HM].
Qed.

Lemma conversion_mass n G t A T r (P : @CertificateFor n G t A)
  (PC : CertificateFor G T (𝓤 r)) e HE B :
  nodes t <= B -> nodes A <= B -> nodes T <= B ->
  structure_mass (raw PC) <= B ->
  structure_mass (raw (conversion_certificate P PC e HE)) <=
    structure_mass (raw P)+4*B+1.
Proof. intros; cbn [conversion_certificate raw structure_mass]; lia. Qed.

Lemma binder_mass n G A A' a t T
  (PA : @CertificateFor n G A (𝓤 a)) e (HE : witnessed e A A')
  (P : CertificateFor (G & A) t T) B C :
  context_mass G <= B -> nodes A <= B -> nodes A' <= B ->
  structure_mass (raw PA) <= B ->
  8*B+12 <= C ->
  structure_mass (raw (binder_certificate PA e HE P)) <=
    structure_mass (raw P)*(structure_mass (raw P)+C).
Proof.
  intros; eapply Nat.le_trans; [apply binder_packet_mass |].
  apply Nat.mul_le_mono_l; lia.
Qed.

Lemma beta_mass_fields n G Ann body T u A U a r
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body T)
  (PU : CertificateFor G u A) (PC : CertificateFor G U (𝓤 r)) d HD e HE B C :
  context_mass G <= B -> nodes Ann <= B -> nodes u <= B -> nodes A <= B ->
  nodes (body ◁ u) <= B -> nodes (T ◁ u) <= B -> nodes U <= B ->
  structure_mass (raw PA) <= B -> structure_mass (raw PC) <= B ->
  64*(B+1) <= C ->
  structure_mass (raw (beta_packet PA PB PU PC d HD e HE)) <=
    structure_mass (raw PB)*
      (structure_mass (raw PU)+2*C+(B+1)*structure_mass (raw PB))+C.
Proof.
  intros HG HAnn Hu HA Hout Htype HU HPA HPC HC.
  pose (PU' := conversion_certificate PU PA d HD).
  assert (Harg : structure_mass (raw PU') <= structure_mass (raw PU)+4*B+1)
    by (apply conversion_mass; assumption).
  pose proof (substitution_packet_mass _ _ _ _ _ _ PB PU') as HS.
  assert (Hsub : structure_mass (raw (substitution_certificate PB PU')) <=
    structure_mass (raw PB)*
      (structure_mass (raw PU)+2*C+(B+1)*structure_mass (raw PB))).
  { eapply Nat.le_trans; [exact HS |].
    apply Nat.mul_le_mono_l.
    assert (HH : S (nodes u)*structure_mass (raw PB) <=
      (B+1)*structure_mass (raw PB)) by (apply Nat.mul_le_mono_r; lia).
    lia. }
  unfold beta_packet; fold PU'.
  eapply Nat.le_trans with (m :=
    structure_mass (raw (substitution_certificate PB PU'))+4*B+1).
  - apply conversion_mass; assumption.
  - lia.
Qed.

End CertificateStructurePackets.
Print Assumptions CertificateStructurePackets.substitution_packet_mass.
Print Assumptions CertificateStructurePackets.binder_packet_mass.
Print Assumptions CertificateStructurePackets.product_parts_mass.
Print Assumptions CertificateStructurePackets.beta_mass_fields.
