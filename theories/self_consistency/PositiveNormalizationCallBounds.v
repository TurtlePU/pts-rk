(** Main-call counts for the actual eager execution trees, independently of
    stored-field volume and primitive syntax charges. Every raw input and
    None outcome is included. Callback bounds use returned child data, never
    accumulated child work. No typing, checking, native witness, syntax-size
    or runtime bound is asserted. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationStratified PositiveNormalizationSubstitutionBounds
  PositiveNormalizationSubstitutionOutput PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionTrace PositiveNormalizationExecution.

Module PositiveNormalizationCallBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
  PositiveNormalizationSubstitutionOutput.PositiveNormalizationSubstitutionOutput
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution.PositiveNormalizationExecution.

Ltac call_arithmetic :=
  unfold main_calls, normal_size, atomic_size, step_size in *;
  cbn [reject_run normal_record atomic_record step_record app_record wrap main_calls
    execution history_calls child map fst normal_size atomic_size step_size
    encodeN encodeA encodeW code_size Nat.add] in *;
  rewrite ?Nat.pow_1_r in *; lia.

Theorem substitution_zero_calls :
  (forall d m n t u du,
    main_calls(substitute_run 0 m n d t u du) <= normal_size d) /\
  (forall d m n t u du,
    main_calls(@subA_run_with 0 reject_run d m n t u du) <= atomic_size d) /\
  (forall d m n t u du,
    main_calls(@subW_run_with 0 reject_run d m n t u du) <= step_size d).
Proof.
  change (substitute_run 0) with (sub_run 0 reject_run); unfold sub_run.
  apply certificates_induction.
  - intros a IH m n t u du; specialize(IH m n t u du); cbn[subN_run_with].
    call_arithmetic.
  - intros da IHA db IHB m n t u du; destruct t; cbn[subN_run_with]; try call_arithmetic.
    specialize(IHA m n t1 u du); specialize(IHB(S m)n t2 u du); call_arithmetic.
  - intros w IHW q IHQ m n t u du; cbn[subN_run_with].
    destruct(witness_target_costed t w)as[v c]; destruct v as[v|]; [|call_arithmetic].
    specialize(IHW m n t u du); specialize(IHQ m n v u du); call_arithmetic.
  - intros m n t u du; destruct t; cbn[subA_run_with]; call_arithmetic.
  - intros m n t u du; destruct t; cbn[subA_run_with]; call_arithmetic.
  - intros da IHA db IHB m n t u du; destruct t; cbn[subA_run_with]; try call_arithmetic.
    specialize(IHA m n t1 u du); specialize(IHB(S m)n t2 u du); call_arithmetic.
  - intros df IHF dx IHX m n t u du; destruct t; cbn[subA_run_with]; try call_arithmetic.
    specialize(IHF m n t1 u du); specialize(IHX m n t2 u du).
    destruct(outcome(subA_run_with 0 reject_run df t1 u du))as[[a|q]|];
      destruct(outcome(subN_run_with 0 reject_run dx t2 u du)); try call_arithmetic.
    destruct(subst_at_costed m n t1 u)as[f' cf];
      destruct(subst_at_costed m n t2 u)as[x' cx]; cbn[reject_run]; call_arithmetic.
  - intros da IHA dx IHX m n t u du; destruct t; cbn[subW_run_with]; try call_arithmetic.
    destruct t1; try call_arithmetic.
    specialize(IHA m n t1_1 u du); specialize(IHX m n t2 u du); call_arithmetic.
  - intros w IH m n t u du; destruct t; cbn[subW_run_with]; try call_arithmetic.
    specialize(IH m n t1 u du); call_arithmetic.
Qed.

Theorem application_one_calls df : forall n (f u:Term nat n) du,
  main_calls(apply_run 1 n df f u du) <= normal_size df.
Proof.
  change(forall n (f u:Term nat n) du,
    main_calls(app_run_with 1 (substitute_run 0) df f u du)<=normal_size df).
  induction df as[a|da IHA db IHB|w q IH]; intros n f u du; cbn[app_run_with].
  - call_arithmetic.
  - destruct f; try call_arithmetic.
    pose proof(proj1 substitution_zero_calls db 0 n f2 u du); call_arithmetic.
  - destruct(witness_target_costed f w)as[g c]; destruct g as[g|]; [|call_arithmetic].
    specialize(IH n g u du); call_arithmetic.
Qed.

Lemma power_callback_calls B a b x y z :
  4<=B -> x<=B^a -> y<=B^b -> z<=B^a -> 1+x+y+z<=B^(3+a+b).
Proof.
  intros HB HX HY HZ; pose proof(power_positive B a ltac:(lia)).
  pose proof(power_positive B b ltac:(lia)).
  eapply Nat.le_trans with(m:=8*B^a*B^b); [nia|].
  repeat rewrite Nat.pow_add_r; apply Nat.mul_le_mono_r;
    apply Nat.mul_le_mono_r; cbn[Nat.pow]; nia.
Qed.

Lemma stage_one_returned_head d m n t u du q :
  outcome(@subA_run_with 1 (apply_run 1) d m n t u du)=Some(inr q) ->
  normal_size q <= (4*normal_size du)^atomic_size d.
Proof.
  intro E; rewrite(proj1(proj2(sub_runs_erasure 1 (apply_run 1)(apply_at 1)
    (apply_run_erasure 1)))d m n t u du)in E.
  exact(proj1(proj2 substitution_one_certificate_bounds)d m n t u du (inr q) E).
Qed.

Theorem substitution_one_calls :
  (forall d m n t u du,
    main_calls(substitute_run 1 m n d t u du) <= (4*normal_size du)^normal_size d) /\
  (forall d m n t u du,
    main_calls(@subA_run_with 1 (apply_run 1) d m n t u du) <= (4*normal_size du)^atomic_size d) /\
  (forall d m n t u du,
    main_calls(@subW_run_with 1 (apply_run 1) d m n t u du) <= (4*normal_size du)^step_size d).
Proof.
  change (substitute_run 1) with (sub_run 1 (apply_run 1)); unfold sub_run.
  apply certificates_induction.
  - intros a IH m n t u du; specialize(IH m n t u du); cbn[subN_run_with].
    pose proof(power_unary _ _ _ (replacement_base du) IH); call_arithmetic.
  - intros da IHA db IHB m n t u du; destruct t; cbn[subN_run_with];
      try(pose proof(power_positive (4*normal_size du) (normal_size(NLambda da db)) ltac:(pose proof(replacement_base du);lia));call_arithmetic).
    specialize(IHA m n t1 u du); specialize(IHB(S m)n t2 u du).
    pose proof(power_binary _ _ _ _ _ (replacement_base du) IHA IHB); call_arithmetic.
  - intros w IHW q IHQ m n t u du; cbn[subN_run_with].
    destruct(witness_target_costed t w)as[v c]; destruct v as[v|].
    + specialize(IHW m n t u du); specialize(IHQ m n v u du).
      pose proof(power_binary _ _ _ _ _ (replacement_base du) IHW IHQ); call_arithmetic.
    + pose proof(power_positive (4*normal_size du)(normal_size(NExpand w q))ltac:(pose proof(replacement_base du);lia));call_arithmetic.
  - intros m n t u du; destruct t; cbn[subA_run_with]; pose proof(replacement_base du); call_arithmetic.
  - intros m n t u du; destruct t; cbn[subA_run_with]; pose proof(replacement_base du); call_arithmetic.
  - intros da IHA db IHB m n t u du; destruct t; cbn[subA_run_with];
      try(pose proof(power_positive (4*normal_size du)(atomic_size(AProduct da db))ltac:(pose proof(replacement_base du);lia));call_arithmetic).
    specialize(IHA m n t1 u du); specialize(IHB(S m)n t2 u du).
    pose proof(power_binary _ _ _ _ _ (replacement_base du) IHA IHB); call_arithmetic.
  - intros df IHF dx IHX m n t u du; destruct t; cbn[subA_run_with];
      try(pose proof(power_positive (4*normal_size du)(atomic_size(AApplication df dx))ltac:(pose proof(replacement_base du);lia));call_arithmetic).
    specialize(IHF m n t1 u du); specialize(IHX m n t2 u du).
    pose proof(power_binary _ _ _ _ _ (replacement_base du) IHF IHX)as HPair.
    destruct(outcome(subA_run_with 1 (apply_run 1) df t1 u du))as[[a|q]|]eqn:EH;
      destruct(outcome(subN_run_with 1 (apply_run 1) dx t2 u du))as[qx|]eqn:EX; try call_arithmetic.
    pose proof(stage_one_returned_head df m n t1 u du q EH)as HHead.
    destruct(subst_at_costed m n t1 u)as[f' cf]; destruct(subst_at_costed m n t2 u)as[x' cx].
    pose proof(application_one_calls q (m+n) f' x' qx)as HApp.
    assert(HC:main_calls(apply_run 1 (m+n)q f' x' qx)<=(4*normal_size du)^atomic_size df)by lia.
    pose proof(power_callback_calls _ _ _ _ _ _ (replacement_base du) IHF IHX HC); call_arithmetic.
  - intros da IHA dx IHX m n t u du; destruct t; cbn[subW_run_with];
      try(pose proof(power_positive (4*normal_size du)(step_size(WBeta da dx))ltac:(pose proof(replacement_base du);lia));call_arithmetic).
    destruct t1; try(pose proof(power_positive (4*normal_size du)(step_size(WBeta da dx))ltac:(pose proof(replacement_base du);lia));call_arithmetic).
    specialize(IHA m n t1_1 u du); specialize(IHX m n t2 u du).
    pose proof(power_binary _ _ _ _ _ (replacement_base du) IHA IHX); call_arithmetic.
  - intros w IH m n t u du; destruct t; cbn[subW_run_with];
      try(pose proof(power_positive (4*normal_size du)(step_size(WFunction w))ltac:(pose proof(replacement_base du);lia));call_arithmetic).
    specialize(IH m n t1 u du).
    pose proof(power_unary _ _ _ (replacement_base du) IH); call_arithmetic.
Qed.

Theorem application_two_calls df : forall n (f u:Term nat n) du,
  main_calls(apply_run 2 n df f u du) <= (4*normal_size du)^normal_size df.
Proof.
  change(forall n (f u:Term nat n) du,
    main_calls(app_run_with 2 (substitute_run 1) df f u du)<=(4*normal_size du)^normal_size df).
  induction df as[a|da IHA db IHB|w q IH]; intros n f u du; cbn[app_run_with].
  - pose proof(power_positive (4*normal_size du)(normal_size(NAtomic a))ltac:(pose proof(replacement_base du);lia));call_arithmetic.
  - destruct f; try(pose proof(power_positive (4*normal_size du)(normal_size(NLambda da db))ltac:(pose proof(replacement_base du);lia));call_arithmetic).
    pose proof(proj1 substitution_one_calls db 0 n f2 u du)as HBody.
    pose proof(power_binary (4*normal_size du)(normal_size da)(normal_size db)0 _
      (replacement_base du)ltac:(lia)HBody);call_arithmetic.
  - destruct(witness_target_costed f w)as[g c]; destruct g as[g|].
    + specialize(IH n g u du).
      pose proof(power_binary (4*normal_size du)(step_size w)(normal_size q)0 _
        (replacement_base du)ltac:(lia)IH);call_arithmetic.
    + pose proof(power_positive (4*normal_size du)(normal_size(NExpand w q))ltac:(pose proof(replacement_base du);lia));call_arithmetic.
Qed.

End PositiveNormalizationCallBounds.
Print Assumptions PositiveNormalizationCallBounds.substitution_zero_calls.
Print Assumptions PositiveNormalizationCallBounds.application_one_calls.
Print Assumptions PositiveNormalizationCallBounds.substitution_one_calls.
Print Assumptions PositiveNormalizationCallBounds.application_two_calls.
