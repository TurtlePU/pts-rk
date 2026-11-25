(** A single elementary envelope for all annotations in a cached proof.
    This is an initialization bound, not a bound for repeated transport. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateClassifierErasure
  CertificateClassifierBounds CertificateClassifierMass CertificateMass CertificatePacketMass
  CertificateBetaMass CertificateHereditaryCache.

Module CertificateCacheMass.
Import NativeProofCodes.NativeProofCodes CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateClassifierMass.CertificateClassifierMass
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass
  CertificateBetaMass.CertificateBetaMass CertificateHereditaryCache.CertificateHereditaryCache.

Lemma stamp_mass n (p : Certificate n) c :
  certificate_mass (stamp p c) =
    2+nodes (subject p)+3*nodes (type p)+certificate_mass p+certificate_mass (snd c).
Proof. cbn [stamp certificate_mass equality_mass]; lia. Qed.

Definition cache_coefficient M D := envelope M D+10*(M+1)^2.

Theorem decorated_mass n (p : Certificate n) : forall G H M D,
  certificate_mass p+context_mass G <= M ->
  (forall i, certificate_mass (snd (H i)) <= M) -> height p <= D ->
  certificate_mass (decorate p G H) <= certificate_mass p*cache_coefficient M D.
Proof.
  induction p as [n i|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H M D HP HH HD.
  all: match goal with |- certificate_mass (decorate ?p _ _) <= _ =>
    pose proof (execute_mass _ p G H M HP HH) as HC;
    pose proof (envelope_mono M (height p) D HD) as HEnv;
    assert (HS : nodes (subject p) <= M) by
      (eapply Nat.le_trans; [apply subject_mass | lia]);
    assert (HT : nodes (type p) <= M^2) by
      (eapply Nat.le_trans; [apply type_mass | apply Nat.pow_le_mono_l; lia])
  end.
  all: assert (HF : envelope M D+3+M+3*M^2 <= cache_coefficient M D)
    by (unfold cache_coefficient; cbn [Nat.pow]; nia).
  all: cbn [certificate_mass height] in HP,HD.
  - cbn [decorate]; rewrite stamp_mass; cbn [certificate_mass subject type] in HS,HT |- *.
    nia.
  - cbn [decorate]; rewrite stamp_mass; cbn [execute] in HC.
    cbn [certificate_mass subject type] in HS,HT |- *; nia.
  - specialize (IHp G H M D ltac:(lia) HH ltac:(lia)).
    specialize (IHq (G & A) (extend H a p) M D
      ltac:(cbn [context_mass]; lia) (extend_mass n H a p M ltac:(lia) HH) ltac:(lia)).
    cbn [decorate]; rewrite stamp_mass; cbn [certificate_mass subject type] in HS,HT |- *; nia.
  - specialize (IHp G H M D ltac:(lia) HH ltac:(lia)).
    specialize (IHq (G & A) (extend H a p) M D
      ltac:(cbn [context_mass]; lia) (extend_mass n H a p M ltac:(lia) HH) ltac:(lia)).
    cbn [decorate]; rewrite stamp_mass; cbn [certificate_mass subject type] in HS,HT |- *; nia.
  - specialize (IHp G H M D ltac:(lia) HH ltac:(lia)).
    specialize (IHq G H M D ltac:(lia) HH ltac:(lia)).
    cbn [decorate]; rewrite stamp_mass; cbn [certificate_mass subject type] in HS,HT |- *; nia.
  - specialize (IHp G H M D ltac:(lia) HH ltac:(lia)).
    cbn [decorate]; rewrite stamp_mass; cbn [execute snd] in HC |- *.
    cbn [certificate_mass subject type] in HS,HT |- *; nia.
Qed.

End CertificateCacheMass.
Print Assumptions CertificateCacheMass.decorated_mass.
