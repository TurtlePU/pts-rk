(** The fixed numerical checker for full PTSe certificates. The new binary
    bounds measure THIS raw source tree. They do not bound an elaborated
    six-rule certificate obtained from existential original-typing adequacy. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  CertificateAdequacy ExplicitJudgments ExplicitRuleCodes ExplicitProofChecker
  ProofBinaryCodec.

Module ExplicitBinaryProofs.
Import ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes.

Definition proof_check p : bool :=
  match ProofBinaryCodec.decode p with
  | Some c => ExplicitProofChecker.check c
  | None => false
  end.
Definition proof_of_bottom p : bool :=
  match ProofBinaryCodec.decode p with
  | Some c => ExplicitProofChecker.accepts_bottom c
  | None => false
  end.
Definition quote {n G t A} (d : @typ n G t A) :=
  ProofBinaryCodec.encode (ExplicitProofChecker.quote_typing d).

Theorem quoted_proof_checked n G t A (d : @typ n G t A) : proof_check (quote d) = true.
Proof.
  unfold proof_check,quote; rewrite ProofBinaryCodec.roundtrip.
  apply ExplicitProofChecker.typing_quotation_checked.
Qed.
Theorem bottom_coverage t (d : typ ε t NativeProofCodes.NativeProofCodes.Bottom) :
  proof_of_bottom (quote d) = true.
Proof.
  unfold proof_of_bottom,quote; rewrite ProofBinaryCodec.roundtrip.
  apply ExplicitProofChecker.bottom_complete.
Qed.
Theorem bottom_original p : proof_of_bottom p = true ->
  exists t, @Typing.typ nat RankSorts 0 ε t NativeProofCodes.NativeProofCodes.Bottom.
Proof.
  unfold proof_of_bottom; destruct (ProofBinaryCodec.decode p) as [c|]; [|discriminate].
  apply ExplicitProofChecker.bottom_sound.
Qed.

Theorem accepted_raw_bound p : proof_check p = true ->
  exists c, ProofBinaryCodec.decode p = Some c /\
    ProofBinaryCodec.encode c = p /\ ExplicitProofChecker.check c = true /\
    S (code_size c) <= ProofBinaryCodec.bitlength p /\
    2 ^ (ProofBinaryCodec.bitlength p - 1) <= p.
Proof.
  unfold proof_check; destruct (ProofBinaryCodec.decode p) as [c|] eqn:E; [|discriminate].
  intro H; exists c; split; [reflexivity|].
  pose proof (ProofBinaryCodec.decode_exact p c E) as EC.
  split; [exact EC|]; split; [exact H|]; split.
  - apply (proj1 (ProofBinaryCodec.decoded_size p c E)).
  - rewrite <- EC; apply ProofBinaryCodec.encoded_lower.
Qed.

(** This one-way existence theorem preserves arbitrary positive judgments,
    so its force is not the vacuity of the externally empty Bottom case. *)
Theorem accepted_typing_has_original_certificate p c n (G : Ctx nat n) t A :
  ProofBinaryCodec.decode p = Some c -> proof_check p = true ->
  ExplicitProofChecker.claim c = encode_judgment (TypingJudgment G t A) ->
  exists q : NativeProofCodes.NativeProofCodes.Certificate n,
    NativeProofCodes.NativeProofCodes.check G q = true /\
    NativeProofCodes.NativeProofCodes.matches q t A.
Proof.
  intros HD HP HC; unfold proof_check in HP; rewrite HD in HP.
  assert (HJ : provable (TypingJudgment G t A)).
  { apply ExplicitProofChecker.checker_adequacy; exists c; auto. }
  destruct HJ as [H]; apply source_certificate_exists; exact H.
Qed.

Theorem malformed_rejected p : ProofBinaryCodec.decode p = None ->
  proof_check p = false /\ proof_of_bottom p = false.
Proof. intro H; unfold proof_check,proof_of_bottom; rewrite H; auto. Qed.

End ExplicitBinaryProofs.
Print Assumptions ExplicitBinaryProofs.quoted_proof_checked.
Print Assumptions ExplicitBinaryProofs.bottom_coverage.
Print Assumptions ExplicitBinaryProofs.bottom_original.
Print Assumptions ExplicitBinaryProofs.accepted_raw_bound.
Print Assumptions ExplicitBinaryProofs.accepted_typing_has_original_certificate.
Print Assumptions ExplicitBinaryProofs.malformed_rejected.
