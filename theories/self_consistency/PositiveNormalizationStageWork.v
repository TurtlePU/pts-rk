(** Successful literal runs retain their exact output, stage-erased call tree
    and declared primitive charge when the stage allowance increases. Only the
    first field of each worker frame (its stored stage) is erased. No typing or
    checking premise is used. Field volume and peak are not asserted equal;
    serialization time, bit runtime and native witnesses are not measured. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionTrace PositiveNormalizationExecution.
Import ListNotations.

Module PositiveNormalizationStageWork.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution.PositiveNormalizationExecution.

Fixpoint strip_stages (h:history) : history :=
 match h with Call k fs cs=>Call k (tl fs) (map strip_stages cs) end.

Lemma strip_stages_calls h : history_calls(strip_stages h)=history_calls h.
Proof.
 revert h;apply history_induction;intros k fs cs H.
 cbn[strip_stages history_calls];f_equal.
 induction H as[|h cs HH HC IH];cbn;[reflexivity|now rewrite HH,IH].
Qed.

Definition RunAgreement {A}(x y:run A) : Prop :=
 outcome x=outcome y /\
 strip_stages(execution x)=strip_stages(execution y) /\
 primitive_charge x=primitive_charge y.
Definition RunExtends {A}(x y:run A) : Prop :=
 forall out,outcome x=Some out->RunAgreement x y.
Definition AppRunExtends (ap aq:AppRun) :=
 forall n d f u du,RunExtends(ap n d f u du)(aq n d f u du).
Definition SubRunExtends (sb sc:SubRun) :=
 forall m n d t u du,RunExtends(sb m n d t u du)(sc m n d t u du).
Definition ChildAgreement (x y:history*nat) :=
 strip_stages(fst x)=strip_stages(fst y) /\ snd x=snd y.

Lemma child_agreement A(x y:run A) :
 RunAgreement x y->ChildAgreement(child x)(child y).
Proof. unfold RunAgreement,ChildAgreement,child;cbn;tauto. Qed.
Lemma children_agreement cs ds : Forall2 ChildAgreement cs ds ->
 map(fun x=>strip_stages(fst x))cs=map(fun x=>strip_stages(fst x))ds /\
 fold_right(fun x z=>snd x+z)0 cs=fold_right(fun x z=>snd x+z)0 ds.
Proof.
 intro H;induction H as[|x y cs ds[HH HC]H[IH IC]];
 cbn[map fold_right];[tauto|rewrite HH,HC,IH,IC;tauto].
Qed.
Lemma wrap_agreement A k stage stage' fs (out:option A) local cs ds :
 Forall2 ChildAgreement cs ds ->
 RunAgreement(wrap k(stage::fs)out local cs)(wrap k(stage'::fs)out local ds).
Proof.
 intro H;destruct(children_agreement cs ds H)as[HH HC].
 unfold RunAgreement;cbn[wrap outcome execution primitive_charge strip_stages tl].
 rewrite !map_map;rewrite HH,HC;repeat split;reflexivity.
Qed.

Ltac children_done := repeat first [apply child_agreement;assumption|constructor].
Ltac success H :=
 cbn[normal_record atomic_record step_record app_record wrap outcome pair_out option_map]in H;
 try discriminate.

Theorem substitution_run_extension stage stage' ap aq : AppRunExtends ap aq ->
 (forall d m n t u du,RunExtends(@subN_run_with stage ap d m n t u du)
   (@subN_run_with stage' aq d m n t u du)) /\
 (forall d m n t u du,RunExtends(@subA_run_with stage ap d m n t u du)
   (@subA_run_with stage' aq d m n t u du)) /\
 (forall d m n t u du,RunExtends(@subW_run_with stage ap d m n t u du)
   (@subW_run_with stage' aq d m n t u du)).
Proof.
 intro HA;apply certificates_induction.
 - intros a IH m n t u du out H;cbn[subN_run_with]in H|-*.
   destruct(outcome(subA_run_with stage ap a t u du))as[q|]eqn:E;success H.
   pose proof(IH m n t u du q E)as HR.
   destruct HR as[EO [EH EC]];pose proof(IH m n t u du q E)as HR.
   rewrite E in EO;rewrite <-EO;cbn[option_map].
   apply wrap_agreement;children_done.
 - intros da IHA db IHB m n t u du out H;destruct t;
     cbn[subN_run_with]in H|-*;success H.
   destruct(outcome(subN_run_with stage ap da t1 u du))as[a|]eqn:EA;success H.
   destruct(outcome(@subN_run_with stage ap db (S m)n t2 u du))as[b|]eqn:EB;success H.
   pose proof(IHA m n t1 u du a EA)as RA;pose proof(IHB (S m)n t2 u du b EB)as RB.
   destruct RA as[EOA [EHA ECA]];destruct RB as[EOB [EHB ECB]].
   pose proof(IHA m n t1 u du a EA)as RA;pose proof(IHB (S m)n t2 u du b EB)as RB.
   rewrite EA in EOA;rewrite EB in EOB;rewrite <-EOA,<-EOB;cbn[pair_out].
   apply wrap_agreement;children_done.
 - intros w IHW q IHQ m n t u du out H;cbn[subN_run_with]in H|-*.
   destruct(witness_target_costed t w)as[v c]eqn:EV;cbn in H|-*.
   destruct v as[v|];success H.
   destruct(outcome(subW_run_with stage ap w t u du))as[w'|]eqn:EW;success H.
   destruct(outcome(subN_run_with stage ap q v u du))as[q'|]eqn:EQ;success H.
   pose proof(IHW m n t u du w' EW)as RW;pose proof(IHQ m n v u du q' EQ)as RQ.
   destruct RW as[EOW [EHW ECW]];destruct RQ as[EOQ [EHQ ECQ]].
   pose proof(IHW m n t u du w' EW)as RW;pose proof(IHQ m n v u du q' EQ)as RQ.
   rewrite EW in EOW;rewrite EQ in EOQ;rewrite <-EOW,<-EOQ;cbn[pair_out].
   apply wrap_agreement;children_done.
 - intros m n t u du out H;destruct t;cbn[subA_run_with]in H|-*;success H.
   apply wrap_agreement;constructor.
 - intros m n t u du out H;destruct t;cbn[subA_run_with]in H|-*;success H.
   destruct(cut_variable m n f);apply wrap_agreement;constructor.
 - intros da IHA db IHB m n t u du out H;destruct t;
     cbn[subA_run_with]in H|-*;success H.
   destruct(outcome(subN_run_with stage ap da t1 u du))as[a|]eqn:EA;success H.
   destruct(outcome(@subN_run_with stage ap db (S m)n t2 u du))as[b|]eqn:EB;success H.
   pose proof(IHA m n t1 u du a EA)as RA;pose proof(IHB (S m)n t2 u du b EB)as RB.
   destruct RA as[EOA [EHA ECA]];destruct RB as[EOB [EHB ECB]].
   pose proof(IHA m n t1 u du a EA)as RA;pose proof(IHB (S m)n t2 u du b EB)as RB.
   rewrite EA in EOA;rewrite EB in EOB;rewrite <-EOA,<-EOB;cbn[pair_out].
   apply wrap_agreement;children_done.
 - intros df IHF dx IHX m n t u du out H;destruct t;
     cbn[subA_run_with]in H|-*;success H.
   destruct(outcome(subA_run_with stage ap df t1 u du))as[[a|q]|]eqn:EF;success H;
   destruct(outcome(subN_run_with stage ap dx t2 u du))as[x|]eqn:EX;success H.
   + pose proof(IHF m n t1 u du(inl a)EF)as RF;pose proof(IHX m n t2 u du x EX)as RX.
     destruct RF as[EOF [EHF ECF]];destruct RX as[EOX [EHX ECX]].
     pose proof(IHF m n t1 u du(inl a)EF)as RF;pose proof(IHX m n t2 u du x EX)as RX.
     rewrite EF in EOF;rewrite EX in EOX;rewrite <-EOF,<-EOX.
     apply wrap_agreement;children_done.
   + destruct(subst_at_costed m n t1 u)as[f' cf]eqn:ESF;
     destruct(subst_at_costed m n t2 u)as[x' cx]eqn:ESX;cbn in H|-*.
     destruct(outcome(ap (m+n)q f' x' x))as[z|]eqn:EZ;success H.
     pose proof(IHF m n t1 u du(inr q)EF)as RF;pose proof(IHX m n t2 u du x EX)as RX.
     pose proof(HA (m+n)q f' x' x z EZ)as RZ.
     destruct RF as[EOF [EHF ECF]];destruct RX as[EOX [EHX ECX]];destruct RZ as[EOZ [EHZ ECZ]].
     pose proof(IHF m n t1 u du(inr q)EF)as RF;pose proof(IHX m n t2 u du x EX)as RX.
     pose proof(HA (m+n)q f' x' x z EZ)as RZ.
     rewrite EF in EOF;rewrite EX in EOX;rewrite EZ in EOZ.
     rewrite <-EOF,<-EOX;cbn;rewrite <-EOZ;cbn[option_map].
     apply wrap_agreement;children_done.
 - intros da IHA dx IHX m n t u du out H;destruct t;
     cbn[subW_run_with]in H|-*;success H.
   destruct t1;success H.
   destruct(outcome(subN_run_with stage ap da t1_1 u du))as[a|]eqn:EA;success H.
   destruct(outcome(subN_run_with stage ap dx t2 u du))as[x|]eqn:EX;success H.
   pose proof(IHA m n t1_1 u du a EA)as RA;pose proof(IHX m n t2 u du x EX)as RX.
   destruct RA as[EOA [EHA ECA]];destruct RX as[EOX [EHX ECX]].
   pose proof(IHA m n t1_1 u du a EA)as RA;pose proof(IHX m n t2 u du x EX)as RX.
   rewrite EA in EOA;rewrite EX in EOX;rewrite <-EOA,<-EOX;cbn[pair_out].
   apply wrap_agreement;children_done.
 - intros w IH m n t u du out H;destruct t;cbn[subW_run_with]in H|-*;success H.
   destruct(outcome(subW_run_with stage ap w t1 u du))as[q|]eqn:E;success H.
   pose proof(IH m n t1 u du q E)as HR.
   destruct HR as[EO [EH EC]];pose proof(IH m n t1 u du q E)as HR.
   rewrite E in EO;rewrite <-EO;cbn[option_map].
   apply wrap_agreement;children_done.
Qed.

Corollary sub_run_extension stage stage' ap aq :
 AppRunExtends ap aq->SubRunExtends(sub_run stage ap)(sub_run stage' aq).
Proof. intros H m n d;apply(substitution_run_extension stage stage' ap aq H). Qed.

Theorem application_run_extension stage stage' sb sc :
 SubRunExtends sb sc->AppRunExtends(app_run stage sb)(app_run stage' sc).
Proof.
 intros HS n d;revert n;induction d as[a|da IHA db IHB|w q IH];
 intros n f u du out H;cbn[app_run app_run_with]in H|-*;success H.
 - apply wrap_agreement;constructor.
 - destruct f;success H.
   destruct(outcome(sb 0 n db f2 u du))as[q|]eqn:E;success H.
   pose proof(HS 0 n db f2 u du q E)as HR.
   destruct HR as[EO [EH EC]];pose proof(HS 0 n db f2 u du q E)as HR.
   rewrite E in EO;rewrite <-EO;cbn[option_map].
   apply wrap_agreement;children_done.
 - destruct(witness_target_costed f w)as[g c]eqn:EG;cbn in H|-*.
   destruct g as[g|];success H.
   destruct(outcome(app_run_with stage sb q g u du))as[d|]eqn:E;success H.
   pose proof(IH n g u du d E)as HR.
   destruct HR as[EO [EH EC]];pose proof(IH n g u du d E)as HR.
   unfold app_run in EO.
   rewrite E in EO;rewrite <-EO;cbn[option_map].
   apply wrap_agreement;children_done.
Qed.

Theorem workers_successor_work r :
 AppRunExtends(apply_run r)(apply_run(S r)) /\
 SubRunExtends(substitute_run r)(substitute_run(S r)).
Proof.
 induction r as[|r[HA HS]].
 - assert(H:AppRunExtends(apply_run 0)(apply_run 1))by
     (intros n d f u du out E;discriminate).
   split;[exact H|apply sub_run_extension;exact H].
 - assert(H:AppRunExtends(apply_run(S r))(apply_run(S(S r)))).
   { apply application_run_extension;exact HS. }
   split;[exact H|apply sub_run_extension;exact H].
Qed.

Theorem workers_stage_work r q : r<=q ->
 AppRunExtends(apply_run r)(apply_run q) /\
 SubRunExtends(substitute_run r)(substitute_run q).
Proof.
 intro H;induction H as[|q H[HA HS]].
 - split;intros;intros out E;unfold RunAgreement;repeat split;reflexivity.
 - destruct(workers_successor_work q)as[EA ES];split.
   + intros n d f u du out E.
     destruct(HA n d f u du out E)as[EO [EH EC]].
     assert(EQ:outcome(apply_run q n d f u du)=Some out)by now rewrite <-EO.
     destruct(EA n d f u du out EQ)as[EO' [EH' EC']].
     unfold RunAgreement;repeat split;congruence.
   + intros m n d t u du out E.
     destruct(HS m n d t u du out E)as[EO [EH EC]].
     assert(EQ:outcome(substitute_run q m n d t u du)=Some out)by now rewrite <-EO.
     destruct(ES m n d t u du out EQ)as[EO' [EH' EC']].
     unfold RunAgreement;repeat split;congruence.
Qed.

Lemma agreement_calls A(x y:run A) : RunAgreement x y->main_calls x=main_calls y.
Proof.
 intros[_ [H _]];apply(f_equal history_calls)in H.
 rewrite !strip_stages_calls in H;exact H.
Qed.
Theorem application_stage_work r q n d f u du out : r<=q ->
 outcome(apply_run r n d f u du)=Some out ->
 outcome(apply_run q n d f u du)=Some out /\
 strip_stages(execution(apply_run r n d f u du))=
   strip_stages(execution(apply_run q n d f u du)) /\
 main_calls(apply_run r n d f u du)=main_calls(apply_run q n d f u du) /\
 primitive_charge(apply_run r n d f u du)=primitive_charge(apply_run q n d f u du).
Proof.
 intros HL E;pose proof(proj1(workers_stage_work r q HL)n d f u du out E)as H.
 pose proof(agreement_calls _ _ _ H);destruct H as[EO [EH EC]];repeat split;congruence.
Qed.
Theorem substitution_stage_work r q m n d t u du out : r<=q ->
 outcome(substitute_run r m n d t u du)=Some out ->
 outcome(substitute_run q m n d t u du)=Some out /\
 strip_stages(execution(substitute_run r m n d t u du))=
   strip_stages(execution(substitute_run q m n d t u du)) /\
 main_calls(substitute_run r m n d t u du)=main_calls(substitute_run q m n d t u du) /\
 primitive_charge(substitute_run r m n d t u du)=primitive_charge(substitute_run q m n d t u du).
Proof.
 intros HL E;pose proof(proj2(workers_stage_work r q HL)m n d t u du out E)as H.
 pose proof(agreement_calls _ _ _ H);destruct H as[EO [EH EC]];repeat split;congruence.
Qed.

End PositiveNormalizationStageWork.
Print Assumptions PositiveNormalizationStageWork.substitution_run_extension.
Print Assumptions PositiveNormalizationStageWork.application_run_extension.
Print Assumptions PositiveNormalizationStageWork.workers_stage_work.
Print Assumptions PositiveNormalizationStageWork.application_stage_work.
Print Assumptions PositiveNormalizationStageWork.substitution_stage_work.
