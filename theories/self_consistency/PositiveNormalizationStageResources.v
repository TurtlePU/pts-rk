(** The literal stage fields of every raw worker history are bounded by its
    initial allowance. Successful stage agreement consequently transfers full
    recorded resources, including these fields, at linear overhead per call.
    No typing, checking or native resource-admission premise is added. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes
 PositiveNormalizationCertificates PositiveNormalizationSerialization
 PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution PositiveNormalizationExecutionAccounting
 PositiveNormalizationStageWork.
Import ListNotations.

Module PositiveNormalizationStageResources.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution.PositiveNormalizationExecution
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationStageWork.PositiveNormalizationStageWork.

Inductive Stages (q:nat) : history -> Prop :=
| bounded_stage : forall k r fs cs, r<=q -> Forall (Stages q) cs ->
    Stages q (Call k (encode_nat r::fs) cs).

Lemma stages_mono r q h : r<=q -> Stages r h -> Stages q h.
Proof.
 intro HR;revert h;apply(history_induction(fun h=>Stages r h->Stages q h)).
 intros k fs cs IH H;inversion H as[k' r' fs' cs' HB HC];subst.
 constructor;[lia|].
 rewrite Forall_forall in IH,HC|-*;eauto.
Qed.

Definition RunStages {A} q (r:run A) := Stages q (execution r).

Lemma wrap_stages A q k r fs (out:option A) local cs :
 r<=q -> Forall (fun c=>Stages q(fst c)) cs ->
 RunStages q(wrap k(encode_nat r::fs)out local cs).
Proof.
 intros HR HC;unfold RunStages,wrap;cbn[execution];constructor;[exact HR|].
 induction HC;cbn[map];constructor;assumption.
Qed.

Lemma child_stages A q (r:run A) : RunStages q r -> Stages q(fst(child r)).
Proof. exact(fun H=>H). Qed.

Ltac stages_done :=
 unfold normal_record,atomic_record,step_record,app_record,fields;
 apply wrap_stages;[assumption|];
 repeat first [apply child_stages; eauto|constructor].

Theorem substitution_run_stages stage ap q : stage<=q ->
 (forall n d f u du, RunStages q(ap n d f u du)) ->
 (forall d m n t u du,RunStages q(@subN_run_with stage ap d m n t u du)) /\
 (forall d m n t u du,RunStages q(@subA_run_with stage ap d m n t u du)) /\
 (forall d m n t u du,RunStages q(@subW_run_with stage ap d m n t u du)).
Proof.
 intros HS HA;apply certificates_induction.
 - intros a IH m n t u du;cbn[subN_run_with];stages_done.
 - intros da IHA db IHB m n t u du;destruct t;cbn[subN_run_with];stages_done.
 - intros w IHW d IHD m n t u du;cbn[subN_run_with].
   destruct(witness_target_costed t w)as[v c];destruct v;stages_done.
 - intros m n t u du;destruct t;cbn[subA_run_with];stages_done.
 - intros m n t u du;destruct t;cbn[subA_run_with];stages_done.
 - intros da IHA db IHB m n t u du;destruct t;cbn[subA_run_with];stages_done.
 - intros df IHF dx IHX m n t u du;destruct t;cbn[subA_run_with];try stages_done.
   destruct(outcome(subA_run_with stage ap df t1 u du))as[[a|d]|];
   destruct(outcome(subN_run_with stage ap dx t2 u du));try stages_done.
   destruct(subst_at_costed m n t1 u)as[f' cf];
   destruct(subst_at_costed m n t2 u)as[x' cx];stages_done.
 - intros da IHA dx IHX m n t u du;destruct t;cbn[subW_run_with];try stages_done.
   destruct t1;stages_done.
 - intros w IH m n t u du;destruct t;cbn[subW_run_with];stages_done.
Qed.

Theorem application_run_stages stage sb q : stage<=q ->
 (forall m n d t u du, RunStages q(sb m n d t u du)) ->
 forall d n f u du,RunStages q(@app_run_with stage sb d n f u du).
Proof.
 intros HS HB d;induction d as[a|da IHA db IHB|w d IH];intros n f u du.
 - cbn[app_run_with];stages_done.
 - destruct f;cbn[app_run_with];stages_done.
 - cbn[app_run_with];destruct(witness_target_costed f w)as[g c];
   destruct g;stages_done.
Qed.

Theorem workers_run_stages stage :
 (forall n d f u du, RunStages stage(apply_run stage n d f u du)) /\
 (forall m n d t u du, RunStages stage(substitute_run stage m n d t u du)).
Proof.
 induction stage as[|r[HA HS]].
 - assert(HR:forall n d f u du,RunStages 0(reject_run n d f u du)).
   { intros;unfold reject_run,app_record,fields;apply wrap_stages;[lia|constructor]. }
   split;[exact HR|].
   intros;apply(proj1(substitution_run_stages 0 reject_run 0 (Nat.le_refl 0) HR)).
 - assert(HB:forall m n d t u du,RunStages(S r)(substitute_run r m n d t u du)).
   { intros;unfold RunStages;eapply stages_mono with(r:=r);[lia|apply HS]. }
   assert(HAP:forall n d f u du,RunStages(S r)(apply_run(S r)n d f u du)).
   { intros;apply(application_run_stages(S r)(substitute_run r)(S r));[lia|exact HB]. }
   split;[exact HAP|].
   intros;apply(proj1(substitution_run_stages(S r)(apply_run(S r))(S r)
      (Nat.le_refl(S r))HAP)).
Qed.

Lemma strip_call_volume k fs cs :
 history_volume(strip_stages(Call k fs cs))=
 fields_volume(tl fs)+fold_right(fun h z=>history_volume(strip_stages h)+z)0 cs.
Proof.
 cbn[strip_stages history_volume];unfold fields_volume;f_equal.
 induction cs;cbn[map fold_right];congruence.
Qed.

Lemma strip_stages_volume h : history_volume(strip_stages h)<=history_volume h.
Proof.
 revert h;apply history_induction;intros k fs cs IH.
 rewrite strip_call_volume;cbn[history_volume].
 assert(HF:fields_volume(tl fs)<=fields_volume fs)by(destruct fs;cbn[fields_volume tl fold_right];lia).
 unfold fields_volume in *;induction IH;cbn[fold_right]in *;lia.
Qed.

Lemma children_stage_volume M cs :
 Forall(fun h=>history_volume h<=history_volume(strip_stages h)+M*history_calls h)cs ->
 fold_right(fun h z=>history_volume h+z)0 cs <=
 fold_right(fun h z=>history_volume(strip_stages h)+z)0 cs+
 M*fold_right(fun h z=>history_calls h+z)0 cs.
Proof. intro H;induction H;cbn[fold_right];nia. Qed.

Theorem stages_volume q h : Stages q h ->
 history_volume h<=history_volume(strip_stages h)+(2*q+1)*history_calls h.
Proof.
 revert h;apply(history_induction(fun h=>Stages q h->
   history_volume h<=history_volume(strip_stages h)+(2*q+1)*history_calls h)).
 intros k fs cs IH H;inversion H as[k' r' fs' cs' HB HC];subst.
 rewrite strip_call_volume;cbn[history_volume history_calls tl].
 pose proof(nat_code_value_bound r')as HR.
 assert(HCS:Forall(fun h=>history_volume h<=history_volume(strip_stages h)+
     (2*q+1)*history_calls h)cs).
 { rewrite Forall_forall in IH,HC|-*;eauto. }
 pose proof(children_stage_volume (2*q+1)cs HCS)as HV.
 change(code_size(encode_nat r')+fields_volume fs'+
   fold_right(fun h z=>history_volume h+z)0 cs<=
   fields_volume fs'+fold_right(fun h z=>history_volume(strip_stages h)+z)0 cs+
   (2*q+1)*(1+fold_right(fun h z=>history_calls h+z)0 cs)).
 nia.
Qed.

Theorem agreement_resource_bound A (enc:A->code) (x y:run A) q :
 RunAgreement x y -> RunStages q y ->
 run_resource enc y<=run_resource enc x+(2*q+1)*main_calls x.
Proof.
 intros H HS;pose proof(agreement_calls A x y H)as HN.
 destruct H as[HO[HT HC]].
 pose proof(stages_volume q(execution y)HS)as HV.
 rewrite <-HT in HV;pose proof(strip_stages_volume(execution x)).
 unfold run_resource,main_calls,field_volume in *;rewrite <-HO;nia.
Qed.

Corollary application_stage_resources r q n d f u du out : r<=q ->
 outcome(apply_run r n d f u du)=Some out ->
 run_resource encodeN(apply_run q n d f u du)<=
 run_resource encodeN(apply_run r n d f u du)+
 (2*q+1)*main_calls(apply_run r n d f u du).
Proof.
 intros HR HO;apply agreement_resource_bound.
 - exact(proj1(workers_stage_work r q HR)n d f u du out HO).
 - apply workers_run_stages.
Qed.

Corollary substitution_stage_resources r q m n d t u du out : r<=q ->
 outcome(substitute_run r m n d t u du)=Some out ->
 run_resource encodeN(substitute_run q m n d t u du)<=
 run_resource encodeN(substitute_run r m n d t u du)+
 (2*q+1)*main_calls(substitute_run r m n d t u du).
Proof.
 intros HR HO;apply agreement_resource_bound.
 - exact(proj2(workers_stage_work r q HR)m n d t u du out HO).
 - apply workers_run_stages.
Qed.

End PositiveNormalizationStageResources.
Print Assumptions PositiveNormalizationStageResources.workers_run_stages.
Print Assumptions PositiveNormalizationStageResources.agreement_resource_bound.
Print Assumptions PositiveNormalizationStageResources.application_stage_resources.
Print Assumptions PositiveNormalizationStageResources.substitution_stage_resources.
