(** The literal output operation of the lambda-return continuation in
    PositiveNormalizationStratified.app_with. Its three inputs are annotation,
    argument and completed substitution certificates. No output code is an
    input. These data operations do not assert checker acceptance or native
    availability of the completed substitution call. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  PositiveNormalizationCertificates PositiveNormalizationSerialization.
Import ListNotations.

Module PositiveNormalizationFrameCode.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier.

Definition output_code (da du q : code) : code :=
  Pair (Atom CConversion)
    (Pair (Pair (Atom SContract) (Pair da du)) q).

Definition Output da du q := Node (NClosed (atom CConversion))
  (Node (Node (NClosed (atom SContract)) (Node da du)) q).
Definition frame_type := Arrow carrier (Arrow carrier (Arrow carrier carrier)).
Definition frame := close (nlams [(0,C);(1,C);(2,C)]
  (Output (NVar 0) (NVar 1) (NVar 2))) eq_refl.

Theorem frame_type_sorted : Typed ε frame_type (𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Theorem frame_typed : Typed ε frame frame_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition applied da du q := app (app (app frame da) du) q.
Theorem applied_typed da du q :
  Typed ε da carrier -> Typed ε du carrier -> Typed ε q carrier ->
  Typed ε (applied da du q) carrier.
Proof.
  intros Ha Hu Hq. unfold applied.
  eapply arrow_application; [|exact Hq].
  eapply arrow_application; [|exact Hu].
  eapply arrow_application; [exact frame_typed|exact Ha].
Qed.

Lemma frame_beta_schema :
  app (app (app (lift_closed frame) (@var nat 3 (fsucc (fsucc fzero))))
    (var (fsucc fzero))) (var fzero) =ᵝ
  PairTerm (lift_closed (atom CConversion))
    (PairTerm (PairTerm (lift_closed (atom SContract))
      (PairTerm (var (fsucc (fsucc fzero))) (var (fsucc fzero)))) (var fzero)).
Proof. apply (RkEval.convert_equal_sound 2048); vm_compute; reflexivity. Qed.

Theorem applied_beta da du q :
  applied da du q =ᵝ
  PairTerm (atom CConversion)
    (PairTerm (PairTerm (atom SContract) (PairTerm da du)) q).
Proof.
  pose proof (replace_equiv
    (fin_match q (fin_match du (fin_match da (fun i : Fin 0 => match i with end))))
    _ _ frame_beta_schema) as H.
  unfold PairTerm in H. structural_substitution_in H. exact H.
Qed.

Theorem applied_quote_beta da du q :
  applied (quote da) (quote du) (quote q) =ᵝ quote (output_code da du q).
Proof. apply applied_beta. Qed.
Theorem applied_quote_typed da du q :
  Typed ε (applied (quote da) (quote du) (quote q)) carrier.
Proof. apply applied_typed; apply quote_typed. Qed.

Theorem output_size da du q :
  code_size (output_code da du q) = 6 + code_size da + code_size du + code_size q.
Proof. cbn [output_code code_size]; lia. Qed.
Corollary output_bound da du q a u r :
  code_size da <= a -> code_size du <= u -> code_size q <= r ->
  code_size (output_code da du q) <= 6 + a + u + r.
Proof. rewrite output_size; lia. Qed.

Theorem output_certificate da du q :
  output_code
    (PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeN da)
    (PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeN du)
    (PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeN q) =
  PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeN
    (PositiveNormalizationCertificates.PositiveNormalizationCertificates.NExpand
      (PositiveNormalizationCertificates.PositiveNormalizationCertificates.WBeta da du) q).
Proof. reflexivity. Qed.

End PositiveNormalizationFrameCode.
Print Assumptions PositiveNormalizationFrameCode.frame_typed.
Print Assumptions PositiveNormalizationFrameCode.applied_quote_beta.
Print Assumptions PositiveNormalizationFrameCode.output_bound.
