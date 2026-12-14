(** Measured versions of exactly the original source/worker frames.
    Every constructor, scope, annotation, script and optional result is charged. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  CertificateSerialization PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationExecutionTrace PositiveNormalizationExecution PositiveNormalizationSourceExecution
  StructuralSerializationExecution CertificateSerializationExecution SerializationAccounting.
Module SerializedNormalizationFrames.
Import ListNotations NativeProofCodes.NativeProofCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
  StructuralSerializationExecution.StructuralSerializationExecution
  CertificateSerializationExecution.CertificateSerializationExecution
  SerializationAccounting.SerializationAccounting.

Definition fields_run stage cutoff scope t d u du out extra :=
  [nat_run stage;nat_run cutoff;nat_run scope;t;d;u;du;out]++extra.
Lemma fields_measured stage cutoff scope t d u du out extra t' d' u' du' out' extra' :
  measured t t'->measured d d'->measured u u'->measured du du'->measured out out'->
  Forall2 measured extra extra'->Forall2 measured
    (fields stage cutoff scope t d u du out extra)
    (fields_run stage cutoff scope t' d' u' du' out' extra').
Proof. intros;unfold fields,fields_run;apply Forall2_app;
  repeat first [assumption|apply Forall2_cons|apply Forall2_nil|apply nat_measured]. Qed.
Ltac encode_fields := repeat first [assumption|apply nat_measured|apply term_measured|
  apply normal_measured|apply atomic_measured|apply weak_measured|apply optional_measured|
  apply atomic_output_measured|apply atom_measured|apply context_measured|
  apply certificate_measured|progress intros].

Definition normal_frame stage m n d (t:Term nat(S m+n)) (u:Term nat n) du out charge cs extra :=
  frame NormalCall (fields_run stage m n (term_run t) (normal_run d)
    (term_run u) (normal_run du) (optional_run normal_run out) extra) out charge cs.
Theorem normal_refined stage m n d (t:Term nat(S m+n)) (u:Term nat n) du out charge cs ds extra es :
  Forall2 measured extra es->Forall2 child_refined cs ds->
  refined (normal_record stage m n d t u du out charge cs extra)
    (normal_frame stage m n d t u du out charge ds es).
Proof. intros HE HC;unfold normal_record,normal_frame;apply frame_refined;[|exact HC].
  apply fields_measured;encode_fields. Qed.

Definition atomic_frame stage m n d (t:Term nat(S m+n)) (u:Term nat n) du out charge cs extra :=
  frame AtomicCall (fields_run stage m n (term_run t) (atomic_run d)
    (term_run u) (normal_run du) (optional_run atomic_output_run out) extra) out charge cs.
Theorem atomic_refined stage m n d (t:Term nat(S m+n)) (u:Term nat n) du out charge cs ds extra es :
  Forall2 measured extra es->Forall2 child_refined cs ds->
  refined (atomic_record stage m n d t u du out charge cs extra)
    (atomic_frame stage m n d t u du out charge ds es).
Proof. intros HE HC;unfold atomic_record,atomic_frame;apply frame_refined;[|exact HC].
  apply fields_measured;encode_fields. Qed.

Definition step_frame stage m n d (t:Term nat(S m+n)) (u:Term nat n) du out charge cs extra :=
  frame StepCall (fields_run stage m n (term_run t) (weak_run d)
    (term_run u) (normal_run du) (optional_run weak_run out) extra) out charge cs.
Theorem step_refined stage m n d (t:Term nat(S m+n)) (u:Term nat n) du out charge cs ds extra es :
  Forall2 measured extra es->Forall2 child_refined cs ds->
  refined (step_record stage m n d t u du out charge cs extra)
    (step_frame stage m n d t u du out charge ds es).
Proof. intros HE HC;unfold step_record,step_frame;apply frame_refined;[|exact HC].
  apply fields_measured;encode_fields. Qed.

Definition app_frame stage n d (t u:Term nat n) du out charge cs extra :=
  frame AppCall (fields_run stage 0 n (term_run t) (normal_run d)
    (term_run u) (normal_run du) (optional_run normal_run out) extra) out charge cs.
Theorem app_refined stage n d (t u:Term nat n) du out charge cs ds extra es :
  Forall2 measured extra es->Forall2 child_refined cs ds->
  refined (app_record stage n d t u du out charge cs extra)
    (app_frame stage n d t u du out charge ds es).
Proof. intros HE HC;unfold app_record,app_frame;apply frame_refined;[|exact HC].
  apply fields_measured;encode_fields. Qed.

Definition source_fields_run {n}(G:Ctx nat n)(p:Certificate n) out extra :=
  [atom GExtend;atom(source_tag p);nat_run n;
   StructuralSerializationExecution.context_run G;certificate_run p;
   optional_run normal_run out]++extra.
Definition source_frame_run {n}(G:Ctx nat n)(p:Certificate n) out local cs extra :=
  frame NormalCall(source_fields_run G p out extra)out local cs.
Theorem source_refined n (G:Ctx nat n) p out local cs ds extra es :
  Forall2 measured extra es->Forall2 child_refined cs ds->
  refined (source_frame G p out local cs extra) (source_frame_run G p out local ds es).
Proof. intros HE HC;unfold source_frame,source_frame_run;apply frame_refined;[|exact HC].
  unfold source_fields,source_fields_run;apply Forall2_app;[|exact HE].
  repeat first [apply Forall2_cons|apply Forall2_nil|solve [encode_fields]]. Qed.
End SerializedNormalizationFrames.
Print Assumptions SerializedNormalizationFrames.normal_refined.
Print Assumptions SerializedNormalizationFrames.atomic_refined.
Print Assumptions SerializedNormalizationFrames.step_refined.
Print Assumptions SerializedNormalizationFrames.app_refined.
Print Assumptions SerializedNormalizationFrames.source_refined.
