(** Bounded actual native checking witnesses, for arbitrary original checking
    traces and for successful workers at every stage. The constructed term is
    the existing checking endpoint applied to a bounded joint-lift witness.
    This does not assert a native all-stage history producer or admission. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes NamedBeta NamedTemplates
 PositiveNormalizationLiftWitnessBounds PositiveNormalizationLiftEndpoints
 PositiveNormalizationNativeHistoryBounds PositiveNormalizationPartialSoundness PositiveNormalizationSubstitutionBounds
 PositiveNormalizationExecutionAccounting PositiveNormalizationExecution PositiveNormalizationNativeBudgetBounds.
Import ListNotations.

Module PositiveNormalizationNativeCheckingBounds.
Import CommonCodes Core Structural
 PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationTraceAgreement.PositiveNormalizationTraceAgreement
 PositiveNormalizationLiftRealization.PositiveNormalizationLiftRealization
 PositiveNormalizationLiftWitnessBounds.PositiveNormalizationLiftWitnessBounds
 PositiveNormalizationNativeDataBounds.PositiveNormalizationNativeDataBounds
 PositiveNormalizationNativeOperationBounds.PositiveNormalizationNativeOperationBounds
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationNativeHistoryBounds.PositiveNormalizationNativeHistoryBounds
 PositiveNormalizationExecution.PositiveNormalizationExecution
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationStratified.PositiveNormalizationStratified
 PositiveNormalizationPartialSoundness.PositiveNormalizationPartialSoundness
 PositiveNormalizationNativeBudgetBounds.PositiveNormalizationNativeBudgetBounds
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope.

Definition NCheck (atomic:bool)t d b :=NamedBeta.NamedBeta.apply_spine
 (PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace
  (if atomic then PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KA
   else PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN))[t;d;b].
Definition WCheck t w v b :=NamedBeta.NamedBeta.apply_spine
 (PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KW)[t;w;v;b].
Definition checking_heads :=map
 (PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint false)
 [PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN;
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KA;
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KW].
Definition checking_head_weight :=terms_weight checking_heads.
Definition checking_budget k s :=16+checking_head_weight+
 8*field_cap(primitive_envelope s)+point_weight+lift_checking_budget k s.
Definition extract k args :=NamedBeta.NamedBeta.apply_spine
 (PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint false k)args.

Lemma checking_head_bound k :encodingSize
 (PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint false k)
 <=checking_head_weight.
Proof. apply term_in_weight,in_map;destruct k;cbn[In];auto. Qed.
Lemma checking_budget_mono k l s t :k<=l ->s<=t ->checking_budget k s<=checking_budget l t.
Proof.
 intros HK HS;unfold checking_budget.
 pose proof(lift_checking_budget_mono k l s t HK HS).
 pose proof(primitive_envelope_mono s t HS).
 unfold field_cap;nia.
Qed.
Lemma extract_typed k args env result :
 NamedBeta.NamedBeta.NamedSpine ε
  (PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.inputs k)
  (fun _=>None)args env ->
 NamedTemplates.NamedTemplates.evaluate
  (napps(NClosed(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace k))
   (PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint_indices false k))env=Some result ->
 Typed ε(extract k args)result.
Proof.
 intros HS HE;unfold extract;eapply NamedBeta.NamedBeta.named_spine_application with
  (F:=PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint_type false k).
 - exact HS.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - exact HE.
 - apply PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint_typed.
Qed.

Ltac extract_spine :=
 unfold PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.inputs,
  PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.indices;
 repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
  [cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps fold_left
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.C
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.B];
   rewrite ?lift_closed_zero;reflexivity|
   rewrite ?lift_closed_zero;first[match goal with H:Typed _ ?t _|-Typed _ ?t _=>exact H end|
    apply BranchingCarrier.BranchingCarrier.quote_typed|apply GuardedTables.GuardedTables.point_typed]|]);
 apply NamedBeta.NamedBeta.named_spine_nil.
Ltac extract_result :=
 cbn[PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint_indices
  PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.pick
  NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps fold_left
  NCheck WCheck NamedBeta.NamedBeta.apply_spine];rewrite ?lift_closed_zero;reflexivity.

Theorem bounded_checking_realization :
 (forall n t d b,NTrace n t d b ->forall s,encodingSize t<=s ->normal_size d<=s ->
  exists h,Typed ε h(NCheck false(qt t)(qN d)(pt b)) /\encodingSize h<=checking_budget(normal_size d)s) /\
 (forall n t d b,ATrace n t d b ->forall s,encodingSize t<=s ->atomic_size d<=s ->
  exists h,Typed ε h(NCheck true(qt t)(qA d)(pt b)) /\encodingSize h<=checking_budget(atomic_size d)s) /\
 (forall n t d v b,WTrace n t d v b ->forall s,encodingSize t<=s ->step_size d<=s ->
  exists h,Typed ε h(WCheck(qt t)(qW d)(qt v)(pt b)) /\encodingSize h<=checking_budget(step_size d)s).
Proof.
 split;[|split].
 - intros n t d b HT s HS HD.
   destruct(proj1 bounded_trace_lift_realization n t d b HT(S n)0 fsucc
    (fun i=>eq_refl)s ltac:(lia)HS HD)as[h[HH HB]].
   exists(extract PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN
    [qn 0;qt t;qt(shift t);qN d;pt b;h]);split.
   + eapply extract_typed;[extract_spine|extract_result].
   + unfold extract;rewrite apply_spine_size;cbn[length terms_weight fold_right].
     pose proof(checking_head_bound PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN).
     pose proof(primitive_envelope_inflation s)as HI.
     pose proof(qn_size 0(primitive_envelope s)ltac:(lia)).
     pose proof(qt_size n t(primitive_envelope s)ltac:(lia)).
     pose proof(qt_renamed_size n t(S n)0 fsucc(primitive_envelope s)(fun i=>eq_refl)ltac:(lia))as HQ.
     change(encodingSize(qt(shift t))<=field_cap(primitive_envelope s))in HQ.
     pose proof(qN_size d(primitive_envelope s)ltac:(lia));pose proof(point_bound b).
     unfold checking_budget;lia.
 - intros n t d b HT s HS HD.
   destruct(proj1(proj2 bounded_trace_lift_realization)n t d b HT(S n)0 fsucc
    (fun i=>eq_refl)s ltac:(lia)HS HD)as[h[HH HB]].
   exists(extract PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KA
    [qn 0;qt t;qt(shift t);qA d;pt b;h]);split.
   + eapply extract_typed;[extract_spine|extract_result].
   + unfold extract;rewrite apply_spine_size;cbn[length terms_weight fold_right].
     pose proof(checking_head_bound PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KA).
     pose proof(primitive_envelope_inflation s)as HI.
     pose proof(qn_size 0(primitive_envelope s)ltac:(lia)).
     pose proof(qt_size n t(primitive_envelope s)ltac:(lia)).
     pose proof(qt_renamed_size n t(S n)0 fsucc(primitive_envelope s)(fun i=>eq_refl)ltac:(lia))as HQ.
     change(encodingSize(qt(shift t))<=field_cap(primitive_envelope s))in HQ.
     pose proof(qA_size d(primitive_envelope s)ltac:(lia));pose proof(point_bound b).
     unfold checking_budget;lia.
 - intros n t d v b HT s HS HD.
   destruct(proj2(proj2 bounded_trace_lift_realization)n t d v b HT(S n)0 fsucc
    (fun i=>eq_refl)s ltac:(lia)HS HD)as[h[HH HB]].
   exists(extract PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KW
    [qn 0;qt t;qt(shift t);qW d;qt v;qt(shift v);pt b;h]);split.
   + eapply extract_typed;[extract_spine|extract_result].
   + unfold extract;rewrite apply_spine_size;cbn[length terms_weight fold_right].
     pose proof(checking_head_bound PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KW).
     pose proof(primitive_envelope_inflation s)as HI.
     pose proof(PositiveNormalizationCheckingBounds.PositiveNormalizationCheckingBounds.actual_target_bound
      n t d v s HS(proj1(wtrace_agreement _ _ _ _ _ HT)))as HV.
     pose proof(qn_size 0(primitive_envelope s)ltac:(lia)).
     pose proof(qt_size n t(primitive_envelope s)ltac:(lia)).
     pose proof(qt_renamed_size n t(S n)0 fsucc(primitive_envelope s)(fun i=>eq_refl)ltac:(lia))as HQ.
     change(encodingSize(qt(shift t))<=field_cap(primitive_envelope s))in HQ.
     pose proof(qt_size n v(primitive_envelope s)HV).
     pose proof(qt_renamed_size n v(S n)0 fsucc(primitive_envelope s)(fun i=>eq_refl)HV)as HVQ.
     change(encodingSize(qt(shift v))<=field_cap(primitive_envelope s))in HVQ.
     pose proof(qW_size d(primitive_envelope s)ltac:(lia));pose proof(point_bound b).
     unfold checking_budget;lia.
Qed.

(** Resource caps here bound actual recorded runs; they are not acceptance
    predicates. Output acceptance is derived from the successful computation
    and the independently checked inputs. *)
Definition output_checking_budget R :=checking_budget R(primitive_envelope(2^R)).

Lemma peak_resource A(enc:A->code)(r:run A):field_peak r<=run_resource enc r.
Proof.
 unfold field_peak;eapply Nat.le_trans;[apply history_peak_bound|].
 change(field_volume r<=run_resource enc r);unfold run_resource;lia.
Qed.
Lemma returned_code_resource A(enc:A->code)(r:run A)out R:
 outcome r=Some out ->run_resource enc r<=R ->code_size(enc out)<=R.
Proof.
 intros HO HR;pose proof(output_resource_bound A enc r);rewrite HO in H;cbn[output_size]in H;lia.
Qed.
Lemma literal_input_bounds stage cutoff scope n m(t:Term nat n)d(u:Term nat m)du R:
 input_volume stage cutoff scope(encode_term t)d(encode_term u)du<=R ->
 cutoff<=2^R /\ encodingSize t<=2^R /\ encodingSize u<=2^R.
Proof.
 intro H;unfold input_volume in H.
 pose proof(natural_value_encoded cutoff)as HK.
 pose proof(original_encoding_from_code n t)as HT.
 pose proof(original_encoding_from_code m u)as HU.
 assert(HK':2^code_size(encode_nat cutoff)<=2^R)by(apply Nat.pow_le_mono_r;lia).
 assert(HT':2^code_size(encode_term t)<=2^R)by(apply Nat.pow_le_mono_r;lia).
 assert(HU':2^code_size(encode_term u)<=2^R)by(apply Nat.pow_le_mono_r;lia).
 repeat split;lia.
Qed.
Lemma app_inputs_peak stage sb d n(f u:Term nat n)du:
 input_volume stage 0 n(encode_term f)(encodeN d)(encode_term u)(encodeN du)
 <=field_peak(@app_run_with stage sb d n f u du).
Proof.
 destruct d;cbn[app_run_with].
 - unfold app_record;apply record_input_peak.
 - destruct f;unfold app_record;apply record_input_peak.
 - destruct(witness_target_costed f w)as[[v|]charge];unfold app_record;apply record_input_peak.
Qed.
Lemma apply_inputs_peak stage n d(f u:Term nat n)du:
 input_volume stage 0 n(encode_term f)(encodeN d)(encode_term u)(encodeN du)
 <=field_peak(apply_run stage n d f u du).
Proof.
 destruct stage;[unfold apply_run;cbn[workers_run fst reject_run];unfold app_record;apply record_input_peak|].
 change(input_volume(S stage)0 n(encode_term f)(encodeN d)(encode_term u)(encodeN du)<=field_peak(@app_run_with(S stage)(snd(workers_run stage))d n f u du));apply app_inputs_peak.
Qed.
Lemma substitute_inputs_peak stage m n d(t:Term nat(S m+n))(u:Term nat n)du:
 input_volume stage m n(encode_term t)(encodeN d)(encode_term u)(encodeN du)
 <=field_peak(substitute_run stage m n d t u du).
Proof.
 destruct stage;[exact(proj1(sub_runs_input_peak 0 reject_run)d m n t u du)|].
 change(input_volume(S stage)m n(encode_term t)(encodeN d)(encode_term u)(encodeN du)<=field_peak(@subN_run_with(S stage)(apply_run(S stage))d m n t u du)).
 apply(proj1(sub_runs_input_peak(S stage)(apply_run(S stage)))).
Qed.
Lemma bounded_accepted_normal n(t:Term nat n)d R:
 checkN t d=true ->encodingSize t<=primitive_envelope(2^R) ->normal_size d<=R ->
 exists h,Typed ε h(NCheck false(qt t)(qN d)(pt true)) /\encodingSize h<=output_checking_budget R.
Proof.
 intros HT HS HD;pose proof(two_power_large R);pose proof(primitive_envelope_inflation(2^R)).
 destruct(proj1 bounded_checking_realization n t d true
  (proj1 accepted_trace_complete d n t HT)(primitive_envelope(2^R))HS ltac:(lia))as[h[HH HB]].
 exists h;split;[exact HH|];unfold output_checking_budget;eapply Nat.le_trans;[exact HB|apply checking_budget_mono;lia].
Qed.

Theorem application_output_checking stage n d(f u:Term nat n)du out R:
 checkN f d=true ->checkN u du=true ->apply_at stage n d f u du=Some out ->
 run_resource encodeN(apply_run stage n d f u du)<=R ->
 exists h,Typed ε h(NCheck false(qt(app f u))(qN out)(pt true)) /\
 encodingSize h<=output_checking_budget R.
Proof.
 intros HF HU HO HR;assert(HE:outcome(apply_run stage n d f u du)=Some out)
  by(rewrite apply_run_erasure;exact HO).
 pose proof(returned_code_resource _ encodeN _ out R HE HR)as HC.
 assert(HV:input_volume stage 0 n(encode_term f)(encodeN d)(encode_term u)(encodeN du)<=R).
 { eapply Nat.le_trans;[apply apply_inputs_peak|];eapply Nat.le_trans;[apply peak_resource|exact HR]. }
 destruct(literal_input_bounds stage 0 n n n f(encodeN d)u(encodeN du)R HV)as[_[Hf Hu]].
 apply bounded_accepted_normal.
 - exact(apply_at_safe stage n d f u du out HF HU HO).
 - cbn[encodingSize];pose proof(primitive_envelope_inflation(2^R)).
   unfold primitive_envelope;cbn[Nat.pow];nia.
 - exact HC.
Qed.

Theorem substitution_output_checking stage m n d(t:Term nat(S m+n))(u:Term nat n)du out R:
 checkN t d=true ->checkN u du=true ->substitute_at stage m n d t u du=Some out ->
 run_resource encodeN(substitute_run stage m n d t u du)<=R ->
 exists h,Typed ε h(NCheck false(qt(@subst_at nat m n t u))(qN out)(pt true)) /\
 encodingSize h<=output_checking_budget R.
Proof.
 intros HT HU HO HR;assert(HE:outcome(substitute_run stage m n d t u du)=Some out)
  by(rewrite substitute_run_erasure;exact HO).
 pose proof(returned_code_resource _ encodeN _ out R HE HR)as HC.
 assert(HV:input_volume stage m n(encode_term t)(encodeN d)(encode_term u)(encodeN du)<=R).
 { eapply Nat.le_trans;[apply substitute_inputs_peak|];eapply Nat.le_trans;[apply peak_resource|exact HR]. }
 destruct(literal_input_bounds stage m n(S m+n)n t(encodeN d)u(encodeN du)R HV)as[Hm[Ht Hu]].
 apply bounded_accepted_normal.
 - exact(substitute_at_safe stage d m n t u du out HT HU HO).
 - pose proof(encoding_subst_at_uniform m n t u(2^R)Hm Ht Hu).
   unfold primitive_envelope;cbn[Nat.pow];nia.
 - exact HC.
Qed.

Lemma transformed_input_bound stage m n(t:Term nat(S m+n))d(u:Term nat n)du R:
 input_volume stage m n(encode_term t)d(encode_term u)du<=R ->
 encodingSize(@subst_at nat m n t u)<=primitive_envelope(2^R).
Proof.
 intro HV;destruct(literal_input_bounds stage m n(S m+n)n t d u du R HV)as[Hm[Ht Hu]].
 pose proof(encoding_subst_at_uniform m n t u(2^R)Hm Ht Hu).
 unfold primitive_envelope;cbn[Nat.pow];nia.
Qed.
Lemma bounded_accepted_atomic n(t:Term nat n)d R:
 checkA t d=true ->encodingSize t<=primitive_envelope(2^R) ->atomic_size d<=R ->
 exists h,Typed ε h(NCheck true(qt t)(qA d)(pt true)) /\encodingSize h<=output_checking_budget R.
Proof.
 intros HT HS HD;pose proof(two_power_large R);pose proof(primitive_envelope_inflation(2^R)).
 destruct(proj1(proj2 bounded_checking_realization)n t d true
  (proj1(proj2 accepted_trace_complete)d n t HT)(primitive_envelope(2^R))HS ltac:(lia))as[h[HH HB]].
 exists h;split;[exact HH|];unfold output_checking_budget;
 eapply Nat.le_trans;[exact HB|apply checking_budget_mono;lia].
Qed.
Lemma bounded_accepted_step n(t:Term nat n)d R:
 checkW t d=true ->encodingSize t<=primitive_envelope(2^R) ->step_size d<=R ->
 exists v h,witness_target t d=Some v /\
 Typed ε h(WCheck(qt t)(qW d)(qt v)(pt true)) /\encodingSize h<=output_checking_budget R.
Proof.
 intros HT HS HD;pose proof(two_power_large R);pose proof(primitive_envelope_inflation(2^R)).
 destruct(proj2(proj2 accepted_trace_complete)d n t HT)as[v HV].
 destruct(proj2(proj2 bounded_checking_realization)n t d v true HV
  (primitive_envelope(2^R))HS ltac:(lia))as[h[HH HB]].
 exists v,h;split;[exact(proj1(wtrace_agreement _ _ _ _ _ HV))|];split;[exact HH|].
 unfold output_checking_budget;eapply Nat.le_trans;[exact HB|apply checking_budget_mono;lia].
Qed.

Theorem atomic_output_checking stage m n d(t:Term nat(S m+n))(u:Term nat n)du out R:
 checkA t d=true ->checkN u du=true ->subA_with(apply_at stage)d t u du=Some out ->
 run_resource encode_atomic(@subA_run_with stage(apply_run stage)d m n t u du)<=R ->
 match out with
 |inl a=>exists h,Typed ε h(NCheck true(qt(@subst_at nat m n t u))(qA a)(pt true)) /\
    encodingSize h<=output_checking_budget R
 |inr q=>exists h,Typed ε h(NCheck false(qt(@subst_at nat m n t u))(qN q)(pt true)) /\
    encodingSize h<=output_checking_budget R end.
Proof.
 intros HT HU HO HR.
 assert(HE:outcome(@subA_run_with stage(apply_run stage)d m n t u du)=Some out).
 { rewrite(proj1(proj2(sub_runs_erasure stage(apply_run stage)(apply_at stage)(apply_run_erasure stage)))) ;exact HO. }
 pose proof(returned_code_resource _ encode_atomic _ out R HE HR)as HC.
 assert(HV:input_volume stage m n(encode_term t)(encodeA d)(encode_term u)(encodeN du)<=R).
 { eapply Nat.le_trans;[apply(proj1(proj2(sub_runs_input_peak stage(apply_run stage))))|].
   eapply Nat.le_trans;[apply peak_resource|exact HR]. }
 pose proof(transformed_input_bound stage m n t(encodeA d)u(encodeN du)R HV)as HS.
 pose proof(proj1(proj2(substitution_with_safe(apply_at stage)(apply_at_safe stage)))d m n t u du out HT HU HO)as HCheck.
 destruct out as[a|q];cbn[encode_atomic code_size]in HC.
 - apply bounded_accepted_atomic;[exact HCheck|exact HS|unfold atomic_size;lia].
 - apply bounded_accepted_normal;[exact HCheck|exact HS|unfold normal_size;lia].
Qed.

Theorem step_output_checking stage m n d(t:Term nat(S m+n))(u:Term nat n)du out R:
 checkW t d=true ->checkN u du=true ->subW_with(apply_at stage)d t u du=Some out ->
 run_resource encodeW(@subW_run_with stage(apply_run stage)d m n t u du)<=R ->
 exists v h,witness_target(@subst_at nat m n t u)out=Some v /\
 Typed ε h(WCheck(qt(@subst_at nat m n t u))(qW out)(qt v)(pt true)) /\
 encodingSize h<=output_checking_budget R.
Proof.
 intros HT HU HO HR.
 assert(HE:outcome(@subW_run_with stage(apply_run stage)d m n t u du)=Some out).
 { rewrite(proj2(proj2(sub_runs_erasure stage(apply_run stage)(apply_at stage)(apply_run_erasure stage)))) ;exact HO. }
 pose proof(returned_code_resource _ encodeW _ out R HE HR)as HC.
 assert(HV:input_volume stage m n(encode_term t)(encodeW d)(encode_term u)(encodeN du)<=R).
 { eapply Nat.le_trans;[apply(proj2(proj2(sub_runs_input_peak stage(apply_run stage))))|].
   eapply Nat.le_trans;[apply peak_resource|exact HR]. }
 apply bounded_accepted_step.
 - exact(proj2(proj2(substitution_with_safe(apply_at stage)(apply_at_safe stage)))d m n t u du out HT HU HO).
 - exact(transformed_input_bound stage m n t(encodeW d)u(encodeN du)R HV).
 - exact HC.
Qed.

(** Numerical classification of the actual annotated witnesses above. *)
Definition checking_native_constant :=native_constant+16+checking_head_weight.
Local Opaque checking_head_weight native_constant point_weight.

Theorem checking_budget_iteration k s x:
 checking_native_constant<=x ->s<=x ->k<=x ->
 checking_budget k s<=peak_cap(2*k+12)x.
Proof.
 intros HD HS HK.
 assert(HN:native_constant<=x)by(unfold checking_native_constant in HD;lia).
 assert(HHead:checking_head_weight<=x)by(unfold checking_native_constant in HD;lia).
 assert(H16:16<=x)by(unfold checking_native_constant in HD;lia).
 pose proof(native_constants x HN)as HC;decompose[and]HC.
 pose proof(lift_checking_budget_iteration k s x HN HS HK)as HL.
 assert(HF:field_cap(primitive_envelope s)<=peak_cap 2 x).
 { change(field_cap(primitive_envelope s)<=peak_cap 1(primitive_envelope x)).
   apply field_cap_iteration;[pose proof(primitive_envelope_inflation x);lia|apply primitive_envelope_mono;exact HS]. }
 pose proof(peak_cap_depth_mono 2(2*k+11)x ltac:(lia)).
 pose proof(peak_cap_input(2*k+11)x).
 pose proof(cap_scale(2*k+11)x ltac:(lia)).
 unfold checking_budget;replace(2*k+12)with(S(2*k+11))by lia;lia.
Qed.
Corollary checking_budget_elementary k s:k<=s ->
 checking_budget k s<=2^(2^(checking_native_constant+7*s+39)).
Proof.
 intro HK;eapply Nat.le_trans with(m:=peak_cap(2*k+12)(checking_native_constant+s)).
 - apply checking_budget_iteration;lia.
 - eapply Nat.le_trans;[apply peak_cap_elementary|].
   apply Nat.pow_le_mono_r;[lia|];apply Nat.pow_le_mono_r;lia.
Qed.
Theorem output_checking_iteration R x:
 checking_native_constant<=x ->2^R<=x ->
 output_checking_budget R<=peak_cap(2*R+13)x.
Proof.
 intros HD HR;pose proof(primitive_envelope_inflation x);pose proof(two_power_large R).
 pose proof(checking_budget_iteration R(primitive_envelope(2^R))(primitive_envelope x)
  ltac:(lia)(primitive_envelope_mono _ _ HR)ltac:(lia))as HBound.
 change(output_checking_budget R<=peak_cap(2*R+13)x).
 change(output_checking_budget R<=peak_cap(2*R+12)(peak_cap 1 x))in HBound.
 rewrite peak_cap_compose in HBound;replace(2*R+12+1)with(2*R+13)in HBound by lia;exact HBound.
Qed.
Corollary output_checking_elementary R:
 output_checking_budget R<=2^(2^(2^(checking_native_constant+R+7))).
Proof.
 eapply Nat.le_trans with(m:=peak_cap(2*R+13)(checking_native_constant+2^R)).
 - apply output_checking_iteration;lia.
 - eapply Nat.le_trans;[apply peak_cap_elementary|].
   apply Nat.pow_le_mono_r;[lia|];apply Nat.pow_le_mono_r;[lia|].
   pose proof(two_power_large checking_native_constant);pose proof(two_power_large R).
   pose proof(two_power_positive checking_native_constant);pose proof(two_power_positive R).
   rewrite !Nat.pow_add_r;change(2^7)with 128;nia.
Qed.

End PositiveNormalizationNativeCheckingBounds.
Print Assumptions PositiveNormalizationNativeCheckingBounds.bounded_checking_realization.
Print Assumptions PositiveNormalizationNativeCheckingBounds.application_output_checking.
Print Assumptions PositiveNormalizationNativeCheckingBounds.substitution_output_checking.
Print Assumptions PositiveNormalizationNativeCheckingBounds.atomic_output_checking.
Print Assumptions PositiveNormalizationNativeCheckingBounds.step_output_checking.
Print Assumptions PositiveNormalizationNativeCheckingBounds.output_checking_elementary.
