(** Separate peak data and local primitive charges from accumulated work.
    These facts concern the existing execution history and wrap constructor.
    A worker proof must establish the local charge and child bounds; no new
    history, execution premise, native witness or runtime model is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting.

Module PositiveNormalizationTraceBounds.
Import PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting.

Theorem history_volume_cap h B :
  history_peak h <= B -> history_volume h <= history_calls h * B.
Proof.
  revert h; apply (history_induction (fun h =>
    history_peak h <= B -> history_volume h <= history_calls h * B)).
  intros k fs cs IH HB.
  cbn [history_peak] in HB.
  apply Nat.max_lub_iff in HB as [HF HC].
  change (fields_volume fs + fold_right (fun h z => history_volume h+z) 0 cs <=
    (1+fold_right (fun h z => history_calls h+z) 0 cs)*B).
  assert (HS:fold_right (fun h z => history_volume h+z) 0 cs <=
    fold_right (fun h z => history_calls h+z) 0 cs * B).
  { induction IH as [|h cs HH HT IH]; cbn [fold_right] in *; [lia|].
    apply Nat.max_lub_iff in HC as [HHB HCB].
    specialize (HH HHB); specialize (IH HCB); nia. }
  unfold fields_volume; nia.
Qed.

Corollary history_volume_peak h :
  history_volume h <= history_calls h * history_peak h.
Proof. apply history_volume_cap; reflexivity. Qed.

Theorem wrap_peak_bound A k fs (out:option A) local cs B :
  fields_volume fs <= B ->
  Forall (fun c => history_peak (fst c) <= B) cs ->
  field_peak (wrap k fs out local cs) <= B.
Proof.
  intros HF HC; unfold field_peak,wrap.
  cbn [execution history_peak]; apply Nat.max_lub; [exact HF|].
  induction HC as [|[h c] cs HH HT IH]; cbn [map fst]; [lia|].
  apply Nat.max_lub; assumption.
Qed.

Theorem wrap_charge_bound A k fs (out:option A) local cs C :
  local <= C ->
  Forall (fun c => snd c <= C * history_calls (fst c)) cs ->
  primitive_charge (wrap k fs out local cs) <=
    C * main_calls (wrap k fs out local cs).
Proof.
  intros HL HC; unfold main_calls,wrap.
  cbn [primitive_charge execution history_calls].
  induction HC as [|[h c] cs HH HT IH]; cbn [map fst snd fold_right] in *; nia.
Qed.

Theorem run_resource_peak_bound A (enc:A->code) (r:run A) B C :
  field_peak r <= B -> primitive_charge r <= C * main_calls r ->
  run_resource enc r <=
    main_calls r * (1+B+C) + output_size enc (outcome r).
Proof.
  intros HP HC; pose proof (history_volume_cap (execution r) B HP) as HV.
  unfold run_resource,main_calls,field_volume in *; nia.
Qed.

Theorem encoded_history_peak_bound h B :
  history_peak h <= B ->
  code_size (encode_history h) < history_calls h * (6+2*B).
Proof.
  intro H; pose proof (history_volume_cap h B H).
  pose proof (history_code_bound h); nia.
Qed.

End PositiveNormalizationTraceBounds.
Print Assumptions PositiveNormalizationTraceBounds.history_volume_cap.
Print Assumptions PositiveNormalizationTraceBounds.history_volume_peak.
Print Assumptions PositiveNormalizationTraceBounds.wrap_peak_bound.
Print Assumptions PositiveNormalizationTraceBounds.wrap_charge_bound.
Print Assumptions PositiveNormalizationTraceBounds.run_resource_peak_bound.
Print Assumptions PositiveNormalizationTraceBounds.encoded_history_peak_bound.
