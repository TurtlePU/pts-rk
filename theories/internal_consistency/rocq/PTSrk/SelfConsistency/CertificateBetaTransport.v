(** One dependent beta contraction, retaining the supplied type classifier.
    The next classifier execution returns that same certificate literally.
    Annotation conversion is reconstructed from the retained product span. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateSubstitution
  CertificateEqualityOperations CertificatePackets CertificateClassifier
  CertificateClassifierErasure CertificateClassifierBounds CertificateSpanBudget
  CertificateParallelSpans CertificateParallelErasure CertificateSpanPackets.

Module CertificateBetaTransport.
Import NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution
  CertificateEqualityOperations.CertificateEqualityOperations CertificatePackets.CertificatePackets
  CertificateClassifier.CertificateClassifier
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateSpanBudget.CertificateSpanBudget
  CertificateParallelSpans.CertificateParallelSpans CertificateParallelErasure.CertificateParallelErasure
  CertificateSpanPackets.CertificateSpanPackets.

Definition beta_packet {n G Ann body C u A T a r}
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) (PC : CertificateFor G T (𝓤 r))
  d (HD : witnessed d A Ann) e (HE : witnessed e (C ◁ u) T) :
  CertificateFor G (body ◁ u) T :=
  conversion_certificate
    (substitution_certificate PB (conversion_certificate PU PA d HD)) PC e HE.

Lemma beta_budget n G Ann body C u A T a r
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) (PC : CertificateFor G T (𝓤 r)) d HD e HE
  RA RB RU RC k l :
  budget PA RA -> budget PB RB -> budget PU RU -> budget PC RC ->
  span k A Ann -> span l (C ◁ u) T ->
  budget (beta_packet PA PB PU PC d HD e HE)
    (Nat.max (RB + Nat.max (RU+k) RA + l) RC).
Proof.
  intros HA HB HU HC HD' HE'; unfold beta_packet.
  apply conversion_budget; [apply substitution_budget; [exact HB |] | exact HC | exact HE'].
  apply conversion_budget; assumption.
Qed.

Lemma beta_height n G Ann body C u A T a r
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) (PC : CertificateFor G T (𝓤 r)) d HD e HE :
  height (raw (beta_packet PA PB PU PC d HD e HE)) <=
    S (Nat.max (height (raw PB) + S (Nat.max (height (raw PU)) (height (raw PA))))
      (height (raw PC))).
Proof.
  cbn [beta_packet conversion_certificate substitution_certificate raw height].
  apply le_n_S, Nat.max_le_compat_r.
  apply replaced_height.
  intro i; dependent elimination i as [fzero | fsucc j];
    cbn [fin_match conversion_certificate variable_certificate raw height]; lia.
Qed.

Lemma beta_classifier n G Ann body C u A T a r
  (PA : @CertificateFor n G Ann (𝓤 a)) (PB : CertificateFor (G & Ann) body C)
  (PU : CertificateFor G u A) (PC : CertificateFor G T (𝓤 r)) d HD e HE H :
  execute (raw (beta_packet PA PB PU PC d HD e HE)) G H = (r,raw PC).
Proof. reflexivity. Qed.

Theorem beta_preserves n G Ann body u T r
  (P : @CertificateFor n G (app (lam Ann body) u) T)
  (PC : CertificateFor G T (𝓤 r)) R Q :
  budget P R -> budget PC Q ->
  exists P' : CertificateFor G (body ◁ u) T,
    budget P' (Nat.max (3*R) Q) /\
    height (raw P') <= 2*height (raw P) + height (raw PC) + 3 /\
    forall H, execute (raw P') G H = (r,raw PC).
Proof.
  intros HR HQ.
  destruct (application_view _ _ _ _ _ P R HR)
    as [A [B [PF [PU [j [HJ [HF [HU [HBT [HHF [HHU HM]]]]]]]]]]].
  destruct (lambda_view _ _ _ _ _ PF (R-j) HF)
    as [a [C [PA [PB [k [HK [HA [HB [HE [HHA [HHB HMF]]]]]]]]]]].
  destruct (product_projection _ _ _ _ _ _ HE) as [HAnn HCod].
  pose proof (span_symmetric _ _ _ _ HAnn) as HAnn'.
  destruct (span_witness _ _ _ _ HAnn') as [d HD].
  assert (HOut : span (k+j) (C ◁ u) T).
  { eapply span_transitive; [apply span_replace; exact HCod | exact HBT]. }
  destruct (span_witness _ _ _ _ HOut) as [e HE'].
  exists (beta_packet PA PB PU PC d HD e HE'); split.
  - eapply budget_mono.
    + apply beta_budget; eassumption.
    + lia.
  - split.
    + eapply Nat.le_trans; [apply beta_height |]; lia.
    + intro H; apply beta_classifier.
Qed.

Corollary beta_preserves_reconstruct n G (HG : @ContextPacket n G) Ann body u T r
  (P : CertificateFor G (app (lam Ann body) u) T)
  (PC : CertificateFor G T (𝓤 r)) R Q :
  budget P R -> budget PC Q ->
  exists P' : CertificateFor G (body ◁ u) T,
    budget P' (Nat.max (3*R) Q) /\
    height (raw P') <= 2*height (raw P) + height (raw PC) + 3 /\
    output (reconstruct (raw P') G HG (proj1 (raw_checked P'))) = (r,raw PC).
Proof.
  intros HR HQ; destruct (beta_preserves _ _ _ _ _ _ _ P PC R Q HR HQ)
    as [P' [HP [HH HE]]].
  exists P'; split; [exact HP | split; [exact HH |]].
  rewrite reconstruct_erases; apply HE.
Qed.

End CertificateBetaTransport.
Print Assumptions CertificateBetaTransport.beta_preserves.
Print Assumptions CertificateBetaTransport.beta_preserves_reconstruct.
