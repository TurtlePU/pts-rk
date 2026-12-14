(** All-stage, all-input bounds for the literal instrumented workers.
    The numerical functions use only stage and input sizes; no successful
    computation, checker answer, typing or normalization premise defines them.
    They bound the declared execution resource and serialized main-call tree,
    not native auxiliary witnesses, bit runtime or arithmetic-cut admission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting PositiveNormalizationExecutionEnvelope
  PositiveNormalizationExecution PositiveNormalizationExecutionApplicationBound
  PositiveNormalizationExecutionSubstitutionBound.
Import ListNotations.

Module PositiveNormalizationExecutionBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
  PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationExecutionApplicationBound.PositiveNormalizationExecutionApplicationBound
  PositiveNormalizationExecutionSubstitutionBound.PositiveNormalizationExecutionSubstitutionBound.

Lemma reject_run_bound n d(f u:Term nat n)du s :
 inputs_bounded 0 0 n(encodingSize f)(code_size(encodeN d))
   (encodingSize u)(code_size(encodeN du))s ->
 run_resource encodeN(reject_run n d f u du)<=rejected_budget s.
Proof.
 intro H;unfold reject_run,rejected_budget.
 apply app_frame_bound with(s:=s);try exact H.
 - apply local_inflation.
 - pose proof(local_inflation s);unfold inputs_bounded in H;lia.
 - lia.
 - cbn[output_size];pose proof(local_inflation s);unfold inputs_bounded in H;lia.
 - unfold fields_volume;cbn;lia.
 - unfold children_resource;cbn;lia.
Qed.

Theorem workers_resource_bound stage :
 (forall n d f u du s,
   inputs_bounded stage 0 n(encodingSize f)(code_size(encodeN d))
     (encodingSize u)(code_size(encodeN du))s ->
   run_resource encodeN(fst(workers_run stage)n d f u du)
     <=fst(numerical_budgets stage)s) /\
 (forall m n d t u du s,
   inputs_bounded stage m n(encodingSize t)(code_size(encodeN d))
     (encodingSize u)(code_size(encodeN du))s ->
   run_resource encodeN(snd(workers_run stage)m n d t u du)
     <=snd(numerical_budgets stage)s).
Proof.
 induction stage as[|stage[HA HS]];cbn[workers_run numerical_budgets fst snd].
 - split;[exact reject_run_bound|].
   apply substitution_worker_budget;[apply rejected_budget_mono|exact reject_run_bound].
 - pose proof(numerical_budgets_monotone stage)as[HMA HMS].
   unfold application_envelope,substitution_envelope in HMA,HMS.
   assert(HAP:forall n d f u du s,
     inputs_bounded(S stage)0 n(encodingSize f)(code_size(encodeN d))
       (encodingSize u)(code_size(encodeN du))s ->
     run_resource encodeN(app_run(S stage)(snd(workers_run stage))n d f u du)
       <=application_budget(snd(numerical_budgets stage))s).
   { intros n d f u du s H.
     eapply application_worker_budget with(lower:=stage);
       [exact HMS|lia|exact HS|exact H]. }
   split;[exact HAP|].
   apply substitution_worker_budget;[now apply application_budget_mono|exact HAP].
Qed.

Definition application_input stage n d(f u:Term nat n)du :=
 input_envelope stage 0 n(encodingSize f)(code_size(encodeN d))
   (encodingSize u)(code_size(encodeN du)).
Definition substitution_input stage m n d(t:Term nat(S m+n))(u:Term nat n)du :=
 input_envelope stage m n(encodingSize t)(code_size(encodeN d))
   (encodingSize u)(code_size(encodeN du)).

Corollary application_resource_bound stage n d f u du :
 run_resource encodeN(apply_run stage n d f u du)
 <=application_envelope stage(application_input stage n d f u du).
Proof.
 apply(proj1(workers_resource_bound stage));apply input_envelope_bounds.
Qed.
Corollary substitution_resource_bound stage m n d t u du :
 run_resource encodeN(substitute_run stage m n d t u du)
 <=substitution_envelope stage(substitution_input stage m n d t u du).
Proof.
 apply(proj2(workers_resource_bound stage));apply input_envelope_bounds.
Qed.

Definition atomic_input stage m n d(t:Term nat(S m+n))(u:Term nat n)du :=
 input_envelope stage m n(encodingSize t)(code_size(encodeA d))
   (encodingSize u)(code_size(encodeN du)).
Definition step_input stage m n d(t:Term nat(S m+n))(u:Term nat n)du :=
 input_envelope stage m n(encodingSize t)(code_size(encodeW d))
   (encodingSize u)(code_size(encodeN du)).

Corollary atomic_resource_bound stage m n d t u du :
 run_resource encode_atomic(@subA_run_with stage(apply_run stage)d m n t u du)
 <=substitution_envelope stage(atomic_input stage m n d t u du).
Proof.
 pose proof(sub_runs_bound stage(apply_run stage)(application_envelope stage)
   (proj1(numerical_budgets_monotone stage))(proj1(workers_resource_bound stage)))
   as[HN[HA HW]].
 set(s:=atomic_input stage m n d t u du).
 assert(HI:inputs_bounded stage m n(encodingSize t)(code_size(encodeA d))
   (encodingSize u)(code_size(encodeN du))s)by apply input_envelope_bounds.
 assert(HE:substitution_envelope stage s=substitution_budget(application_envelope stage)s)
   by(destruct stage;reflexivity).
 rewrite HE;eapply Nat.le_trans;[exact(HA d m n t u du s HI)|].
 unfold substitution_budget;apply iterate_steps;[apply sub_step_inflation|].
 unfold inputs_bounded in HI;decompose[and]HI;lia.
Qed.
Corollary step_resource_bound stage m n d t u du :
 run_resource encodeW(@subW_run_with stage(apply_run stage)d m n t u du)
 <=substitution_envelope stage(step_input stage m n d t u du).
Proof.
 pose proof(sub_runs_bound stage(apply_run stage)(application_envelope stage)
   (proj1(numerical_budgets_monotone stage))(proj1(workers_resource_bound stage)))
   as[HN[HA HW]].
 set(s:=step_input stage m n d t u du).
 assert(HI:inputs_bounded stage m n(encodingSize t)(code_size(encodeW d))
   (encodingSize u)(code_size(encodeN du))s)by apply input_envelope_bounds.
 assert(HE:substitution_envelope stage s=substitution_budget(application_envelope stage)s)
   by(destruct stage;reflexivity).
 rewrite HE;eapply Nat.le_trans;[exact(HW d m n t u du s HI)|].
 unfold substitution_budget;apply iterate_steps;[apply sub_step_inflation|].
 unfold inputs_bounded in HI;decompose[and]HI;lia.
Qed.

Corollary application_history_bound stage n d f u du :
 code_size(encode_history(execution(apply_run stage n d f u du)))
 <6*application_envelope stage(application_input stage n d f u du).
Proof.
 pose proof(encoded_resource_bound NCert encodeN(apply_run stage n d f u du)).
 pose proof(application_resource_bound stage n d f u du);lia.
Qed.
Corollary substitution_history_bound stage m n d t u du :
 code_size(encode_history(execution(substitute_run stage m n d t u du)))
 <6*substitution_envelope stage(substitution_input stage m n d t u du).
Proof.
 pose proof(encoded_resource_bound NCert encodeN(substitute_run stage m n d t u du)).
 pose proof(substitution_resource_bound stage m n d t u du);lia.
Qed.

End PositiveNormalizationExecutionBounds.
Print Assumptions PositiveNormalizationExecutionBounds.workers_resource_bound.
Print Assumptions PositiveNormalizationExecutionBounds.application_resource_bound.
Print Assumptions PositiveNormalizationExecutionBounds.substitution_resource_bound.
Print Assumptions PositiveNormalizationExecutionBounds.application_history_bound.
Print Assumptions PositiveNormalizationExecutionBounds.substitution_history_bound.

Print Assumptions PositiveNormalizationExecutionBounds.atomic_resource_bound.
Print Assumptions PositiveNormalizationExecutionBounds.step_resource_bound.
