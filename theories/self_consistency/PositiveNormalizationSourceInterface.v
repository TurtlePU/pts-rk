(** External raw-code admission and Bottom refutation through the concrete
    positive-certificate producer. No normalization certificate is added to
    the source input. Native PTS realization and resource bounds remain open. *)
From Stdlib Require Import Bool.Bool PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  StructuralCodes CertificateSerialization WeakHeadBottomSeparation
  PositiveNormalizationCertificates PositiveNormalizationStratified
  PositiveNormalizationSourceCoverage PositiveNormalizationEvaluation
  PositiveNormalizationSerialization.

Module PositiveNormalizationSourceInterface.
Import NativeProofCodes.NativeProofCodes.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Definition encode_output {n} (t : Term nat n) (d : NCert) : code :=
  Pair (Atom Input) (Pair (encode_nat n)
    (Pair (encode_term t)
      (PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeN d))).

Definition output_check (q : code) : bool :=
  match q with
  | Pair (Atom Input) (Pair n (Pair t d)) =>
      match decode_nat n with
      | Some k => PositiveNormalizationSerialization.PositiveNormalizationSerialization.valid k t d
      | None => false
      end
  | _ => false
  end.

Lemma output_encoding n (t : Term nat n) d :
  output_check (encode_output t d) = checkN t d.
Proof.
  unfold output_check, encode_output. rewrite nat_roundtrip.
  apply PositiveNormalizationSerialization.PositiveNormalizationSerialization.valid_encoding.
Qed.

Definition produce_raw (q : code) : option code :=
  match decode_input q with
  | Some (existT _ n (c,p)) =>
      option_map (encode_output (subject p))
        (PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage.produce
          (context c) p)
  | None => None
  end.

Theorem raw_source_admission q : raw_check q = true ->
  exists out, produce_raw q = Some out /\ output_check out = true.
Proof.
  unfold raw_check, produce_raw.
  destruct (decode_input q) as [[n [c p]]|] eqn:E; [|discriminate].
  rewrite andb_true_iff; intros [HC HP].
  destruct (PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage.produce_succeeds
    n p (context c) (context_code_sound c HC) HP) as [d [ED HD]].
  exists (encode_output (subject p) d). split.
  - now rewrite ED.
  - now rewrite output_encoding.
Qed.

Theorem source_evaluation n (G : Ctx nat n) (p : Certificate n) :
  wf G -> check G p = true ->
  exists d u,
    PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage.produce G p = Some d /\
    RkEval.whnf
      (PositiveNormalizationEvaluation.PositiveNormalizationEvaluation.head_budget d)
      (subject p) = RkEval.Finished u.
Proof.
  intros HG HP.
  destruct (PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage.produce_succeeds
    n p G HG HP) as [d [ED HD]].
  destruct (PositiveNormalizationEvaluation.PositiveNormalizationEvaluation.evaluate_accepted
    d n (subject p) HD) as [u [_ HU]].
  exists d,u; auto.
Qed.

Lemma bottom_product_sort n (G : Ctx nat n) :
  Core.Typed G (CommonCodes.lift_closed CommonCodes.Bottom) (𝓤 1).
Proof.
  change (Core.Typed G (Π (𝓤 0) (var fzero)) (𝓤 1)).
  exact (Core.tPi (Core.tU G 0) (Core.tV (G & 𝓤 0) fzero)).
Qed.

Theorem positive_bottom_absent t d :
  checkN t d = true -> ~ Core.Typed ε t CommonCodes.Bottom.
Proof.
  intros HD HT.
  pose proof (Structural.lift_closed_typed
    WeakHeadBottomSeparation.WeakHeadBottomSeparation.probe_context
    t CommonCodes.Bottom HT) as HF.
  assert (HL : checkN (@CommonCodes.lift_closed 1 t) d = true).
  { unfold CommonCodes.lift_closed. now rewrite (proj1 checks_rename). }
  destruct (PositiveNormalizationStratified.PositiveNormalizationStratified.apply_at_succeeds
    1 1 WeakHeadBottomSeparation.WeakHeadBottomSeparation.probe_context
    (CommonCodes.lift_closed t) (var fzero) (𝓤 0) (var fzero)
    d (NAtomic AVar) 1 (Nat.le_refl 1)
    WeakHeadBottomSeparation.WeakHeadBottomSeparation.probe_context_wf
    HF (Core.tV _ fzero) (bottom_product_sort 1 _) HL eq_refl)
    as [dp [_ HP]].
  exact (PositiveNormalizationEvaluation.PositiveNormalizationEvaluation.accepted_probe_refutes_bottom
    t dp HP HT).
Qed.

Theorem source_bottom_rejected (p : Certificate 0) : accepts_bottom p = false.
Proof.
  destruct (accepts_bottom p) eqn:HP; [|reflexivity].
  exfalso. pose proof (bottom_acceptance_sound p HP) as HT.
  unfold accepts_bottom in HP; apply andb_true_iff in HP as [HC _].
  destruct (PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage.closed_source_succeeds
    p HC) as [d [_ HD]].
  exact (positive_bottom_absent (subject p) d HD HT).
Qed.

Theorem raw_bottom_rejected q : raw_bottom_check q = false.
Proof.
  unfold raw_bottom_check; destruct (decode_certificate q 0) as [p|];
    [apply source_bottom_rejected|reflexivity].
Qed.

End PositiveNormalizationSourceInterface.
Print Assumptions PositiveNormalizationSourceInterface.raw_source_admission.
Print Assumptions PositiveNormalizationSourceInterface.source_evaluation.
Print Assumptions PositiveNormalizationSourceInterface.source_bottom_rejected.
Print Assumptions PositiveNormalizationSourceInterface.raw_bottom_rejected.
