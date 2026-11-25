(** Local data/charge interfaces for the unchanged execution frames.
    PeakWork is a compositional bound, not a supplied execution or admission
    condition. Raw output estimates include failure and require no typing or
    checking premise. Declared primitive charges remain distinct from runtime. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationStratified PositiveNormalizationSubstitutionHistory
  PositiveNormalizationSubstitutionBounds PositiveNormalizationOutputBounds
  PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecutionEnvelope PositiveNormalizationTraceBounds.
Import ListNotations.

Module PositiveNormalizationFrameBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationSubstitutionHistory.PositiveNormalizationSubstitutionHistory
  PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
  PositiveNormalizationOutputBounds.PositiveNormalizationOutputBounds
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
  PositiveNormalizationTraceBounds.PositiveNormalizationTraceBounds.

Definition PeakWork {A} C (r:run A) :=
  field_peak r<=C /\ primitive_charge r<=C*main_calls r.
Definition ChildPeakWork C (hc:history*nat) :=
  history_peak(fst hc)<=C /\ snd hc<=C*history_calls(fst hc).

Lemma peak_work_mono A C D (r:run A) :
  C<=D -> PeakWork C r -> PeakWork D r.
Proof. unfold PeakWork; intros H [HP HC]; split; nia. Qed.

Lemma child_peak_work A C (r:run A) :
  PeakWork C r -> ChildPeakWork C (child r).
Proof. exact (fun H=>H). Qed.

Theorem wrap_peak_work A C k fs (out:option A) local cs :
  fields_volume fs<=C -> local<=C -> Forall (ChildPeakWork C) cs ->
  PeakWork C (wrap k fs out local cs).
Proof.
  intros HF HL HC; split.
  - apply wrap_peak_bound; [exact HF|].
    eapply Forall_impl; [|exact HC]; intros c H; exact(proj1 H).
  - apply wrap_charge_bound; [exact HL|].
    eapply Forall_impl; [|exact HC]; intros c H; exact(proj2 H).
Qed.

Lemma local_field_polynomial s :
  4*s*s+14*s+9+primitive_envelope s <=
    primitive_envelope(primitive_envelope s).
Proof.
  assert (H:4*s*s+14*s+9<=primitive_envelope s).
  { unfold primitive_envelope; cbn[Nat.pow]; nia. }
  assert (D:forall x,2*x<=primitive_envelope x).
  { intro x; unfold primitive_envelope; cbn[Nat.pow]; nia. }
  specialize(D(primitive_envelope s)); lia.
Qed.

Theorem frame_fields_bound A (enc:A->code) stage m n nt nu
  (t:Term nat nt) (u:Term nat nu) d du out extra s :
  inputs_bounded stage m n (encodingSize t)(code_size d)
    (encodingSize u)(code_size du)s ->
  output_size enc out<=4*s*s+4 ->
  fields_volume extra<=primitive_envelope s+2 ->
  fields_volume(fields stage m n (encode_term t)d(encode_term u)du
    (optional enc out)extra)<=primitive_envelope(primitive_envelope s).
Proof.
  intros HI HO HE; unfold inputs_bounded in HI; decompose[and]HI.
  unfold fields; rewrite fields_volume_app.
  cbn[fields_volume fold_right].
  change(code_size(encode_nat stage)+
    (code_size(encode_nat m)+(code_size(encode_nat n)+
    (code_size(encode_term t)+(code_size d+(code_size(encode_term u)+
    (code_size du+(code_size(optional enc out)+0)))))))+fields_volume extra
    <=primitive_envelope(primitive_envelope s)).
  unfold optional; rewrite output_encoding_size.
  pose proof(nat_code_value_bound stage);pose proof(nat_code_value_bound m).
  pose proof(nat_code_value_bound n);pose proof(serialized_term_bound nt t).
  pose proof(serialized_term_bound nu u);pose proof(local_field_polynomial s);lia.
Qed.

Theorem record_peak_work A (enc:A->code) k stage m n nt nu
  (t:Term nat nt) (u:Term nat nu) d du out local cs extra s C :
  inputs_bounded stage m n (encodingSize t)(code_size d)
    (encodingSize u)(code_size du)s ->
  output_size enc out<=4*s*s+4 ->
  fields_volume extra<=primitive_envelope s+2 ->
  primitive_envelope(primitive_envelope s)<=C ->
  local<=C -> Forall(ChildPeakWork C)cs ->
  PeakWork C(wrap k(fields stage m n(encode_term t)d(encode_term u)du
    (optional enc out)extra)out local cs).
Proof.
  intros HI HO HE HC HL HCS; apply wrap_peak_work; [|exact HL|exact HCS].
  eapply Nat.le_trans;[eapply frame_fields_bound; eassumption|exact HC].
Qed.

Theorem zero_run_outputs :
  (forall d m n t u du s, normal_size d<=s -> normal_size du<=s ->
    output_size encodeN(outcome(@subN_run_with 0 reject_run d m n t u du))<=4*s*s+4) /\
  (forall d m n t u du s, atomic_size d<=s -> normal_size du<=s ->
    output_size encode_atomic(outcome(@subA_run_with 0 reject_run d m n t u du))<=4*s*s+4) /\
  (forall d m n t u du s, step_size d<=s -> normal_size du<=s ->
    output_size encodeW(outcome(@subW_run_with 0 reject_run d m n t u du))<=4*s*s+4).
Proof.
  destruct(sub_runs_erasure 0 reject_run reject_app (apply_run_erasure 0))as[EN[EA EW]].
  split; [|split]; intros d m n t u du s HD HU.
  - rewrite EN.
    pose proof(proj1 history_certificate_bounds m n d t u du _
      (proj1 histories_complete d m n t u du))as H.
    destruct(subN_with reject_app d t u du)as[q|];
      unfold normal_size in *; cbn[result_size output_size]in *; nia.
  - rewrite EA.
    pose proof(proj1(proj2 history_certificate_bounds) m n d t u du _
      (proj1(proj2 histories_complete) d m n t u du))as H.
    destruct(subA_with reject_app d t u du)as[[a|q]|];
      unfold normal_size,atomic_size in *;
      cbn[result_size atomic_result_size output_size encode_atomic normal_size atomic_size code_size]in *;
      unfold normal_size,atomic_size in *; nia.
  - rewrite EW.
    pose proof(proj2(proj2 history_certificate_bounds) m n d t u du _
      (proj2(proj2 histories_complete) d m n t u du))as H.
    destruct(subW_with reject_app d t u du)as[q|];
      unfold normal_size,step_size in *; cbn[result_size output_size]in *; nia.
Qed.

Theorem one_run_output n df (f u:Term nat n) du s :
  normal_size df<=s -> normal_size du<=s ->
  output_size encodeN(outcome(apply_run 1 n df f u du))<=4*s*s+4.
Proof.
  intros HD HU;rewrite apply_run_erasure.
  pose proof(application_one_result_bound n df f u du)as H.
  destruct(apply_at 1 n df f u du)as[q|];
    unfold normal_size in *;cbn[result_size output_size]in *;nia.
Qed.

End PositiveNormalizationFrameBounds.
Print Assumptions PositiveNormalizationFrameBounds.peak_work_mono.
Print Assumptions PositiveNormalizationFrameBounds.child_peak_work.
Print Assumptions PositiveNormalizationFrameBounds.wrap_peak_work.
Print Assumptions PositiveNormalizationFrameBounds.frame_fields_bound.
Print Assumptions PositiveNormalizationFrameBounds.record_peak_work.
Print Assumptions PositiveNormalizationFrameBounds.zero_run_outputs.
Print Assumptions PositiveNormalizationFrameBounds.one_run_output.
