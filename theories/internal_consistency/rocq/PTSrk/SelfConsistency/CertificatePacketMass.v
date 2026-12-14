(** Bounds for the concrete packet constructors used by the full compiler. *)
From Stdlib Require Import Arith.PeanoNat Logic.Eqdep_dec Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateEqualityOperations CertificatePackets CertificateMass.

Module CertificatePacketMass.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateMass.CertificateMass.

Lemma subject_mass n (p : Certificate n) : nodes (subject p) <= certificate_mass p.
Proof. destruct p; cbn [subject nodes certificate_mass]; lia. Qed.
Lemma typed_subject_mass n G t A (p : @CertificateFor n G t A) : nodes t <= certificate_mass (raw p).
Proof.
  pose proof (subject_mass _ (raw p)) as H.
  destruct (raw_checked p) as [_ [E _]]; rewrite E in H; exact H.
Qed.

Lemma term_equality_unique n (t u : Term nat n) (p q : t = u) : p = q.
Proof.
  apply UIP_dec; intros x y; destruct (term_eqb x y) eqn:E.
  - left; apply term_eqb_correct; exact E.
  - right; intro F; apply term_eqb_correct in F; congruence.
Qed.

Lemma term_transport_identity n (t : Term nat n) (P : Term nat n -> Type)
  (x : P t) (e : t = t) : eq_rect_r P x e = x.
Proof. replace e with (@eq_refl _ t) by apply term_equality_unique; reflexivity. Qed.

Lemma substitution_packet_mass n G A t T u
  (p : @CertificateFor (S n) (G & A) t T) (q : CertificateFor G u A) :
  certificate_mass (raw (substitution_certificate p q)) <=
    certificate_mass (raw p) *
      (certificate_mass (raw q) + context_mass G + 3 + (S (nodes u)) * certificate_mass (raw p)).
Proof.
  cbn [substitution_certificate raw].
  replace (certificate_mass (raw q) + context_mass G + 3)
    with ((certificate_mass (raw q) + context_mass G + 1) + 2) by lia.
  apply certificate_replace_mass.
  - lia.
  - intro i; dependent elimination i as [fzero | fsucc j]; cbn [fin_match nodes]; lia.
  - intro i; dependent elimination i as [fzero | fsucc j].
    + cbn [fin_match]; lia.
    + change (S (nodes (G !! j)) <= certificate_mass (raw q) + context_mass G + 1).
      pose proof (lookup_nodes _ G j); lia.
Qed.

Lemma binder_packet_mass n G A A' a t T
  (pA : @CertificateFor n G A (𝓤 a)) e (HE : witnessed e A A')
  (p : CertificateFor (G & A) t T) :
  certificate_mass (raw (binder_certificate pA e HE p)) <=
    certificate_mass (raw p) *
      (context_mass G + 3 * nodes A + 3 * nodes A' + certificate_mass (raw pA) +
       equality_mass e + 12 + certificate_mass (raw p)).
Proof.
  cbn [binder_certificate raw].
  eapply Nat.le_trans with (m := certificate_mass (raw p) *
    ((context_mass G + 3*nodes A + 3*nodes A' + certificate_mass (raw pA) + equality_mass e + 10)
      + 2 + 1 * certificate_mass (raw p))).
  - apply certificate_replace_mass; [lia|intro i; reflexivity|].
    intro i; dependent elimination i as [fzero | fsucc j].
    + cbn [fin_match conversion_certificate variable_certificate weaken_packet raw certificate_mass].
      rewrite certificate_rename_mass, equality_rename_mass.
      cbn [equality_mass nodes]; cbn [index ctx_top ctx_pred fin_match];
        unfold shift; rewrite !nodes_rename; cbn [nodes]; nia.
    + change (S (nodes ((G & A') !! fsucc j)) <=
        context_mass G + 3*nodes A + 3*nodes A' + certificate_mass (raw pA) + equality_mass e + 10).
      pose proof (lookup_nodes _ (G & A') (fsucc j)); cbn [context_mass] in H; lia.
  - lia.
Qed.

Lemma extract_product_mass n (p : Certificate n) : forall G A B HP ES,
  let parts := extract_product p G A B HP ES in
  certificate_mass (raw (fst (projT2 (projT2 parts)))) +
  certificate_mass (raw (snd (projT2 (projT2 parts)))) <= certificate_mass p.
Proof.
  induction p as [n k|n i T|n T U a b p IHp q IHq|n T t U a p IHp q IHq|
    n t u T U p IHp q IHq|n t T U a p IHp q IHq e];
    intros G A B HP ES; cbn [subject] in ES; try discriminate.
  - injection ES as ET EU; subst T U.
    replace ES with (@eq_refl _ (Π A B)) by apply term_equality_unique.
    cbn [extract_product]; rewrite !term_transport_identity.
    repeat first [progress cbn [raw fst snd projT1 projT2 certificate_mass eq_rect_r eq_sym f_equal] |
      match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end].
    lia.
  - cbn [extract_product].
    repeat first [progress cbn [raw fst snd projT1 projT2] |
      match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end].
    eapply Nat.le_trans; [apply IHp|cbn [certificate_mass]; lia].
Qed.

Theorem product_parts_mass n G A B T (p : @CertificateFor n G (Π A B) T) :
  let parts := product_parts p in
  certificate_mass (raw (fst (projT2 (projT2 parts)))) +
  certificate_mass (raw (snd (projT2 (projT2 parts)))) <= certificate_mass (raw p).
Proof. apply extract_product_mass. Qed.

End CertificatePacketMass.
Print Assumptions CertificatePacketMass.substitution_packet_mass.
Print Assumptions CertificatePacketMass.binder_packet_mass.
Print Assumptions CertificatePacketMass.product_parts_mass.
