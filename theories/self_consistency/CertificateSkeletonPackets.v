(** Direct raw packet operations for transport skeletons. Their equations
    retain literal agreement with the original checked packet constructors,
    while omitting the equality interiors that the recoder will replace. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateRenaming
  CertificateSubstitution CertificateEqualityOperations CertificatePackets
  CertificateTypingSkeleton CertificateSkeletonSubstitution.

Module CertificateSkeletonPackets.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateTypingSkeleton.CertificateTypingSkeleton.

Definition convert {n} t A B a (p q : Certificate n) := ConversionRule t A B a p q (Refl A).
Definition substitute {n} (G : Ctx nat n) u (p : Certificate (S n)) (q : Certificate n) :=
  CertificateSkeletonSubstitution.replace p (fin_match u (@var nat n))
    (fin_match q (fun i=>VariableRule i (G !! i))).
Definition binder {n} (G : Ctx nat n) A A' a (pA : Certificate n) (p : Certificate (S n)) :=
  let z:=convert (var fzero) (shift A') (shift A) a
    (VariableRule fzero (shift A')) (rename_certificate pA fsucc) in
  CertificateSkeletonSubstitution.replace p (@var nat (S n))
    (fin_match z (fun i=>VariableRule (fsucc i) ((G & A') !! fsucc i))).

Lemma convert_agreement n G t A B a (P : @CertificateFor n G t A)
  (Q : CertificateFor G B (𝓤 a)) e HE :
  convert t A B a (strip (raw P)) (strip (raw Q))=strip (raw (conversion_certificate P Q e HE)).
Proof. reflexivity. Qed.

Theorem substitute_agreement n G A t T u (P : @CertificateFor (S n) (G & A) t T)
  (Q : CertificateFor G u A) :
  substitute G u (strip (raw P)) (strip (raw Q))=strip (raw (substitution_certificate P Q)).
Proof.
  unfold substitute; rewrite CertificateSkeletonSubstitution.replace_ignores_equalities.
  cbn [substitution_certificate raw]; apply CertificateSkeletonSubstitution.replace_agreement.
  intro i; dependent elimination i; reflexivity.
Qed.

Theorem binder_agreement n G A A' a t T (PA : @CertificateFor n G A (𝓤 a))
  e (HE : witnessed e A A') (P : CertificateFor (G & A) t T) :
  binder G A A' a (strip (raw PA)) (strip (raw P))=strip (raw (binder_certificate PA e HE P)).
Proof.
  unfold binder; rewrite CertificateSkeletonSubstitution.replace_ignores_equalities.
  cbn [binder_certificate raw]; apply CertificateSkeletonSubstitution.replace_agreement.
  intro i; dependent elimination i as [fzero|fsucc i];
    cbn [fin_match convert conversion_certificate variable_certificate weaken_packet raw strip];
    [rewrite strip_rename|]; reflexivity.
Qed.

End CertificateSkeletonPackets.
Print Assumptions CertificateSkeletonPackets.convert_agreement.
Print Assumptions CertificateSkeletonPackets.substitute_agreement.
Print Assumptions CertificateSkeletonPackets.binder_agreement.
