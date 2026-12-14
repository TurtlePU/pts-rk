(** Initialization bounds for the finite payload-cache layer. The cache
    coefficient is reused; no new normalization premise is introduced. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateClassifierErasure
  CertificateClassifierBounds CertificateClassifierMass CertificateMass CertificateSpanBudget
  CertificateHereditaryCache CertificateCacheBounds CertificateCacheMass CertificatePayloadCache.

Module CertificatePayloadCacheBounds.
Import NativeProofCodes.NativeProofCodes CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateClassifierMass.CertificateClassifierMass
  CertificateMass.CertificateMass CertificateSpanBudget.CertificateSpanBudget
  CertificateHereditaryCache.CertificateHereditaryCache CertificateCacheBounds.CertificateCacheBounds
  CertificateCacheMass.CertificateCacheMass CertificatePayloadCache.CertificatePayloadCache.

Theorem payload_support n (p : Certificate n) : forall G H R Q,
  supported p R -> (forall i, supported (snd (H i)) Q) -> R <= Q ->
  supported (decorate_payloads p G H) (Q+R*height p).
Proof.
  induction p as [n i|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H R Q HP HH HR;
    cbn [decorate_payloads supported height] in HP |- *; try exact I.
  - destruct HP as [HP HQ]; split; eapply supported_mono.
    + apply IHp; eassumption.
    + nia.
    + apply IHq; [exact HQ | | exact HR].
      apply extend_supported; [eapply supported_mono; [exact HP | exact HR] | exact HH].
    + nia.
  - destruct HP as [HP HQ]; split; eapply supported_mono.
    + apply IHp; eassumption.
    + nia.
    + apply IHq; [exact HQ | | exact HR].
      apply extend_supported; [eapply supported_mono; [exact HP | exact HR] | exact HH].
    + nia.
  - destruct HP as [HP HQ]; split; eapply supported_mono.
    + apply IHp; eassumption.
    + nia.
    + apply IHq; eassumption.
    + nia.
  - destruct HP as [k [HK [HP [HQ HE]]]]; exists k; split; [nia | split].
    + eapply supported_mono; [apply IHp; [exact HP | exact HH | lia] |]; nia.
    + split; [|exact HE].
      eapply supported_mono; [apply decorated_supported; eassumption |]; nia.
Qed.

Definition payload_height_bound E h := E+h*h+3*h+1.

Theorem payload_height n (p : Certificate n) : forall G H E,
  height p <= E -> (forall i, height (snd (H i)) <= E) ->
  height (decorate_payloads p G H) <= payload_height_bound E (height p).
Proof.
  induction p as [n i|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H E HP HH;
    cbn [decorate_payloads height] in HP |- *; unfold payload_height_bound.
  - nia.
  - nia.
  - specialize (IHp G H E ltac:(lia) HH).
    specialize (IHq (G & A) (extend H a p) E ltac:(lia)
      (extend_height n H a p E ltac:(lia) HH)).
    unfold payload_height_bound in IHp,IHq; nia.
  - specialize (IHp G H E ltac:(lia) HH).
    specialize (IHq (G & A) (extend H a p) E ltac:(lia)
      (extend_height n H a p E ltac:(lia) HH)).
    unfold payload_height_bound in IHp,IHq; nia.
  - specialize (IHp G H E ltac:(lia) HH); specialize (IHq G H E ltac:(lia) HH).
    unfold payload_height_bound in IHp,IHq; nia.
  - specialize (IHp G H E ltac:(lia) HH).
    pose proof (decorated_height _ q G H E ltac:(lia) HH) as HQ.
    unfold payload_height_bound in IHp; unfold cache_height in HQ; nia.
Qed.

Theorem payload_mass n (p : Certificate n) : forall G H M D,
  certificate_mass p+context_mass G <= M ->
  (forall i, certificate_mass (snd (H i)) <= M) -> height p <= D ->
  certificate_mass (decorate_payloads p G H) <= certificate_mass p*cache_coefficient M D.
Proof.
  induction p as [n i|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H M D HP HH HD.
  all: assert (HC : 1 <= cache_coefficient M D)
    by (unfold cache_coefficient; cbn [Nat.pow]; nia).
  all: cbn [certificate_mass height] in HP,HD;
    cbn [decorate_payloads certificate_mass].
  - nia.
  - nia.
  - specialize (IHp G H M D ltac:(lia) HH ltac:(lia)).
    specialize (IHq (G & A) (extend H a p) M D
      ltac:(cbn [context_mass]; lia) (extend_mass n H a p M ltac:(lia) HH) ltac:(lia)); nia.
  - specialize (IHp G H M D ltac:(lia) HH ltac:(lia)).
    specialize (IHq (G & A) (extend H a p) M D
      ltac:(cbn [context_mass]; lia) (extend_mass n H a p M ltac:(lia) HH) ltac:(lia)); nia.
  - specialize (IHp G H M D ltac:(lia) HH ltac:(lia)).
    specialize (IHq G H M D ltac:(lia) HH ltac:(lia)); nia.
  - specialize (IHp G H M D ltac:(lia) HH ltac:(lia)).
    pose proof (decorated_mass _ q G H M D ltac:(lia) HH ltac:(lia)) as HQ; nia.
Qed.

End CertificatePayloadCacheBounds.
Print Assumptions CertificatePayloadCacheBounds.payload_support.
Print Assumptions CertificatePayloadCacheBounds.payload_height.
Print Assumptions CertificatePayloadCacheBounds.payload_mass.
