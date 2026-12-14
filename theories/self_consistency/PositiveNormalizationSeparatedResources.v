(** Separate proof-processing size from the size that controls normalization
    degree. An elementary expansion of the input proof need only add a fixed
    number of tower levels; its expanded size need not become the height.
    The compiler and source-rank support bounds are NOT assumed proved here. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  StructuralCodes PositiveNormalizationSerialization
  PositiveNormalizationSourceInput PositiveNormalizationSourceCoverage
  PositiveNormalizationSourceExecution PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting PositiveNormalizationSourceOutputResources
  PositiveNormalizationTypedSourceResources PositiveNormalizationTowerCompatibility
  PositiveNormalizationSuppliedTower.

Module PositiveNormalizationSeparatedResources.
Import NativeProofCodes.NativeProofCodes
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSourceInput.PositiveNormalizationSourceInput
  PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  PositiveNormalizationSourceOutputResources.PositiveNormalizationSourceOutputResources
  PositiveNormalizationTypedSourceResources.PositiveNormalizationTypedSourceResources
  PositiveNormalizationTowerCompatibility.PositiveNormalizationTowerCompatibility
  PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.

(** Both inputs may occupy the same supplied tower. In particular [s] need
    not be bounded by the small seed, as the older interface required. *)
Lemma source_output_shared_tower h seed s C :
  s <= tower h seed -> C <= tower h seed ->
  source_output_cap s C <= tower (h+5) (seed+3).
Proof.
  intros HS HC; set (T := tower h seed); fold T in HS, HC.
  assert (HP : 2*(2*s+C+2)^2+10 <= 32*(S T)^2)
    by (cbn [Nat.pow]; nia).
  eapply Nat.le_trans; [apply source_output_cap_elementary|].
  change (tower 3 (2*(2*s+C+2)^2+10) <= tower (h+5) (seed+3)).
  eapply Nat.le_trans with (m := tower 5 (T+3)).
  - change (tower 3 (2*(2*s+C+2)^2+10) <= tower (3+2) (T+3)).
    rewrite tower_composition; apply tower_monotone.
    eapply Nat.le_trans; [exact HP|apply quadratic_tower].
  - unfold T; apply tower_fixed_extension.
Qed.

Theorem separated_source_cap_tower k m s :
  s <= tower k m ->
  source_output_cap s (typed_certificate_cap m) <= tower (k+4*m+18) 2.
Proof.
  intro HS.
  assert (HC : typed_certificate_cap m <= tower (2*m+5) (2*m+5)).
  { unfold typed_certificate_cap, typed_profile_cap.
    replace (2*m+5) with ((2*m+2)+3) by lia.
    apply certificate_bound_tower; reflexivity. }
  set (h := Nat.max k (2*m+5)).
  assert (HI : s <= tower h (2*m+5)).
  { eapply Nat.le_trans; [exact HS|].
    eapply Nat.le_trans with (m := tower k (2*m+5)); [apply tower_monotone; lia|].
    apply tower_height_monotone; unfold h; lia. }
  assert (HO : typed_certificate_cap m <= tower h (2*m+5)).
  { eapply Nat.le_trans; [exact HC|].
    apply tower_height_monotone; unfold h; lia. }
  pose proof (source_output_shared_tower h (2*m+5) s _ HI HO) as HB.
  eapply Nat.le_trans; [exact HB|].
  eapply Nat.le_trans; [apply tower_seed_to_two|].
  apply tower_height_monotone; unfold h; lia.
Qed.

(** This is a theorem about the actual producer, using its proved source
    admission and the independent typed-subject bound. No output-cap or
    successful-history premise is added to source acceptance. *)
Theorem closed_separated_source_resources (p : Certificate 0) s m :
  check ε p = true -> source_input ε p <= s -> encodingSize (subject p) <= m ->
  run_resource encodeN (produce_run ε p) <= source_output_cap s (typed_certificate_cap m) /\
  code_size (encode_history (execution (produce_run ε p))) <=
    source_output_cap s (typed_certificate_cap m).
Proof.
  intros HC HI HM.
  destruct (closed_source_succeeds p HC) as [d [HD HCheck]].
  eapply source_output_resources; [exact HI|rewrite produce_run_erasure; exact HD|].
  eapply closed_normal_certificate_bound;
    [apply certificate_sound; exact HC|exact HCheck|exact HM].
Qed.

Theorem closed_elementary_source_tower (p : Certificate 0) k m :
  check ε p = true -> source_input ε p <= tower k m -> encodingSize (subject p) <= m ->
  run_resource encodeN (produce_run ε p) <= tower (k+4*m+18) 2 /\
  code_size (encode_history (execution (produce_run ε p))) <= tower (k+4*m+18) 2.
Proof.
  intros HC HI HM.
  destruct (closed_separated_source_resources p (tower k m) m HC HI HM) as [HR HH].
  pose proof (separated_source_cap_tower k m (tower k m) (Nat.le_refl _)) as HB.
  split; eapply Nat.le_trans; [exact HR|exact HB|exact HH|exact HB].
Qed.

Definition separated_height_offset k b := k+4*b+18.

(** [k,a,b] must be fixed independently of proof length when this interface
    is instantiated by the explicit-equality compiler. Rank compression
    must bound the actual subject by [cubic_height a b L] separately. *)
Theorem closed_elementary_source_supplied (p : Certificate 0) k a b L z B :
  check ε p = true ->
  source_input ε p <= tower k (cubic_height a b L) ->
  encodingSize (subject p) <= cubic_height a b L ->
  length_threshold (4*a) (separated_height_offset k b) <= L ->
  2^(L-1) <= z -> tower (z/2) 2 <= B ->
  run_resource encodeN (produce_run ε p) <= B /\
  code_size (encode_history (execution (produce_run ε p))) <= B.
Proof.
  intros HC HI HM HL HZ HB.
  destruct (closed_elementary_source_tower p k _ HC HI HM) as [HR HH].
  replace (k+4*cubic_height a b L+18)
    with (cubic_height (4*a) (separated_height_offset k b) L) in HR, HH
    by (unfold cubic_height, separated_height_offset; lia).
  split; eapply supplied_tower_bounds with (N:=L) (L:=L) (p:=z)
    (a:=4*a) (b:=separated_height_offset k b); eauto.
Qed.

Theorem closed_elementary_source_small (p : Certificate 0) k a b L :
  check ε p = true ->
  source_input ε p <= tower k (cubic_height a b L) ->
  encodingSize (subject p) <= cubic_height a b L ->
  L < length_threshold (4*a) (separated_height_offset k b) ->
  let B := tower (cubic_height (4*a) (separated_height_offset k b)
    (length_threshold (4*a) (separated_height_offset k b))) 2 in
  run_resource encodeN (produce_run ε p) <= B /\
  code_size (encode_history (execution (produce_run ε p))) <= B.
Proof.
  intros HC HI HM HL; cbn zeta.
  destruct (closed_elementary_source_tower p k _ HC HI HM) as [HR HH].
  replace (k+4*cubic_height a b L+18)
    with (cubic_height (4*a) (separated_height_offset k b) L) in HR, HH
    by (unfold cubic_height, separated_height_offset; lia).
  split; eapply finite_length_bound with (N:=L) (L:=L); eauto.
Qed.

End PositiveNormalizationSeparatedResources.
Print Assumptions PositiveNormalizationSeparatedResources.source_output_shared_tower.
Print Assumptions PositiveNormalizationSeparatedResources.separated_source_cap_tower.
Print Assumptions PositiveNormalizationSeparatedResources.closed_separated_source_resources.
Print Assumptions PositiveNormalizationSeparatedResources.closed_elementary_source_tower.
Print Assumptions PositiveNormalizationSeparatedResources.closed_elementary_source_supplied.
Print Assumptions PositiveNormalizationSeparatedResources.closed_elementary_source_small.
