(** Classifier formation as a structural transformation of accepted original
    certificates. Context classifier certificates are explicit input data.
    No native typing-correctness theorem or search oracle is used. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificatePackets.

Module CertificateClassifier.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets.

Definition Classifier {n} (G : Ctx nat n) A :=
  sigT (fun a : nat => CertificateFor G A (𝓤 a)).

Fixpoint reconstruct {n} (p : Certificate n) : forall G,
  ContextPacket G -> check G p = true -> Classifier G (type p).
Proof.
  destruct p as [n i|n i T|n A B a b p q|n A t B a p q|
    n f u A B p q|n t A B a p q e]; intros G HG HC;
    cbn [type]; cbn [check] in HC; repeat rewrite andb_true_iff in HC.
  - exists 0; exact (sort_certificate G 0).
  - apply term_eqb_correct in HC; rewrite <- HC; exact (HG i).
  - exists 0; exact (sort_certificate G (Nat.max (S a) b)).
  - destruct HC as [[[HP HQ] EP] EQ]; apply matchesb_correct in EP,EQ.
    pose (PA := {| raw := p; raw_checked := conj HP EP |}).
    destruct (reconstruct _ q (G & A) (extend_context HG PA) HQ) as [b PB].
    destruct EQ as [ES ET]; rewrite ET in PB.
    exists (Nat.max (S a) b); exact (product_certificate PA PB).
  - destruct HC as [[[HP HQ] EP] EQ]; apply matchesb_correct in EP,EQ.
    destruct (reconstruct _ p G HG HP) as [r PF].
    destruct EP as [ES ET]; rewrite ET in PF.
    destruct (product_parts PF) as [a [b [PA PB]]].
    exists b; exact (substitution_certificate PB
      {| raw := q; raw_checked := conj HQ EQ |}).
  - destruct HC as [[[[[[HP HQ] EP] EQ] HE] ES] ET].
    apply matchesb_correct in EQ.
    exists a; exact {| raw := q; raw_checked := conj HQ EQ |}.
Defined.

Definition classify {n G t A} (HG : @ContextPacket n G)
  (p : CertificateFor G t A) : Classifier G A.
Proof.
  destruct (raw_checked p) as [HC [_ ET]].
  rewrite <- ET; exact (reconstruct (raw p) G HG HC).
Defined.

Definition packet {n G t A} (HG : @ContextPacket n G)
  (p : CertificateFor G t A) : TypedPacket G t A.
Proof.
  destruct (classify HG p) as [r q].
  exact {| term_certificate := p; classifier_rank := r; classifier_certificate := q |}.
Defined.

End CertificateClassifier.
Print Assumptions CertificateClassifier.reconstruct.
Print Assumptions CertificateClassifier.classify.
Print Assumptions CertificateClassifier.packet.
