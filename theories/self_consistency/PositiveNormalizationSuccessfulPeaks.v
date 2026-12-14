(** Output-relative data bounds for successful literal workers. The peak
    envelope follows actual call-tree depth; the independent returned-data cap
    is not an input-only bound or a native admission hypothesis. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
 PositiveNormalizationCertificates PositiveNormalizationSerialization
 PositiveNormalizationStratified PositiveNormalizationSubstitutionBounds
 PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecutionEnvelope PositiveNormalizationExecutionSubstitutionBound
 PositiveNormalizationPeakEnvelope PositiveNormalizationFrameBounds
 PositiveNormalizationCertificateGrowth.
Import ListNotations.

Module PositiveNormalizationSuccessfulPeaks.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationStratified.PositiveNormalizationStratified
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution.PositiveNormalizationExecution
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
 PositiveNormalizationExecutionSubstitutionBound.PositiveNormalizationExecutionSubstitutionBound
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope
 PositiveNormalizationFrameBounds.PositiveNormalizationFrameBounds.

Definition run_peak {A}(r:run A)s := peak_cap(3*main_calls r+3)s.
Definition child_local_peak s (hc:history*nat) :=
 history_peak(fst hc)<=peak_cap(3*history_calls(fst hc)+3)s /\
 snd hc<=peak_cap(3*history_calls(fst hc)+3)s*history_calls(fst hc).

Lemma child_local A (r:run A)s : PeakWork(run_peak r s)r ->
 child_local_peak s(child r).
Proof. exact(fun H=>H). Qed.

Lemma wrap_calls A k fs (out:option A)local cs :
 main_calls(wrap k fs out local cs)=1+fold_right(fun hc z=>history_calls(fst hc)+z)0 cs.
Proof.
 unfold main_calls,wrap;cbn[execution].
 induction cs as[|[h c]cs IH];cbn[history_calls map fold_right fst]in *;lia.
Qed.

Lemma child_calls_in (hc:history*nat) cs : In hc cs ->
 history_calls(fst hc)<=fold_right(fun hc z=>history_calls(fst hc)+z)0 cs.
Proof.
 induction cs as[|c cs IH];cbn[In fold_right];[tauto|].
 intros[->|H];[lia|specialize(IH H);lia].
Qed.

Lemma promote_children s cs : Forall(child_local_peak(primitive_envelope s))cs ->
 Forall(ChildPeakWork(peak_cap(3*(1+fold_right(fun hc z=>history_calls(fst hc)+z)0 cs)+3)s))cs.
Proof.
 rewrite !Forall_forall;intros H hc HI.
 specialize(H hc HI);pose proof(child_calls_in hc cs HI)as HC.
 unfold child_local_peak,ChildPeakWork in *;destruct H as[HP HQ].
 assert(HE:peak_cap(3*history_calls(fst hc)+3)(primitive_envelope s)<=
   peak_cap(3*(1+fold_right(fun hc z=>history_calls(fst hc)+z)0 cs)+3)s).
 { rewrite peak_cap_shift;apply peak_cap_depth_mono;lia. }
 split;nia.
Qed.

Lemma wrap_local_peak A k fs (out:option A)local cs s :
 fields_volume fs<=primitive_envelope(primitive_envelope s) ->
 local<=primitive_envelope(primitive_envelope s) ->
 Forall(child_local_peak(primitive_envelope s))cs ->
 PeakWork(run_peak(wrap k fs out local cs)s)(wrap k fs out local cs).
Proof.
 intros HF HL HC;unfold run_peak;rewrite wrap_calls.
 assert(HE:primitive_envelope(primitive_envelope s)<=
   peak_cap(3*(1+fold_right(fun hc z=>history_calls(fst hc)+z)0 cs)+3)s).
 { change(peak_cap 2 s<=peak_cap(3*(1+fold_right(fun hc z=>history_calls(fst hc)+z)0 cs)+3)s);apply peak_cap_depth_mono;lia. }
 apply wrap_peak_work;[lia|lia|now apply promote_children].
Qed.

Lemma record_local_peak A enc kind stage m n nt nu
 (t:Term nat nt)d (u:Term nat nu)du (out:option A)local cs extra s :
 inputs_bounded stage m n(encodingSize t)(code_size d)(encodingSize u)(code_size du)s ->
 output_size enc out<=4*s*s+4 -> fields_volume extra<=primitive_envelope s+2 ->
 local<=primitive_envelope(primitive_envelope s) ->
 Forall(child_local_peak(primitive_envelope s))cs ->
 let r:=wrap kind(fields stage m n(encode_term t)d(encode_term u)du
   (optional enc out)extra)out local cs in PeakWork(run_peak r s)r.
Proof.
 intros HI HO HE HL HC;cbn zeta;apply wrap_local_peak;try assumption.
 eapply frame_fields_bound;eassumption.
Qed.

Definition AppPeak stage (ap:AppRun) := forall n d f u du out C s,
 outcome(ap n d f u du)=Some out -> normal_size out<=C -> normal_size du<=C -> C<=s ->
 inputs_bounded stage 0 n(encodingSize f)(normal_size d)(encodingSize u)(normal_size du)s ->
 PeakWork(run_peak(ap n d f u du)s)(ap n d f u du).
Definition SubPeak stage (sb:SubRun) := forall m n d t u du out C s,
 outcome(sb m n d t u du)=Some out -> normal_size out<=C -> normal_size du<=C -> C<=s ->
 inputs_bounded stage m n(encodingSize t)(normal_size d)(encodingSize u)(normal_size du)s ->
 PeakWork(run_peak(sb m n d t u du)s)(sb m n d t u du).
Definition AppRunInflates(ap:AppRun) := forall n d f u du out,
 outcome(ap n d f u du)=Some out -> normal_size d+normal_size du+3<=normal_size out.

Ltac peak_setup :=
 lazymatch goal with H:inputs_bounded _ _ _ _ _ _ _ ?s|-_=>
 pose proof H as HI;unfold inputs_bounded in HI;
 destruct HI as[Hpos[Hstage[Hm[Hn[Ht[Hd[Hu Hdu]]]]]]];
 pose proof(primitive_envelope_inflation s)as HP;
 pose proof(local_linear(primitive_envelope s))as HPP;
 pose proof(local_linear s)as HL
 end.
Ltac peak_success H :=
 cbn[normal_record atomic_record step_record app_record wrap outcome pair_out option_map]in H;
 try discriminate H.
Ltac peak_guard :=
 unfold inputs_bounded;unfold normal_size,atomic_size,step_size in *;
 cbn[encodingSize encodeN encodeA encodeW code_size]in *;
 repeat split;try lia;
 try match goal with |- @encodingSize _ ?term <= ?limit =>
   let T:=type of term in lazymatch T with Term nat ?scope=>
     change(@encodingSize scope term<=limit);lia end end.
Ltac peak_child IH r result E :=
 lazymatch goal with H:inputs_bounded _ _ _ _ _ _ _ ?input,
 HDU:normal_size _ <= ?cap |- _=>
 let HR:=fresh "HR"in
 assert(HR:PeakWork(run_peak r(primitive_envelope input))r)by
 (eapply IH with(out:=result)(C:=cap)(s:=primitive_envelope input);
 [exact E|cbn[atomic_result_size]in *;
   unfold normal_size,atomic_size,step_size in *;
   cbn[encodeN encodeA encodeW code_size]in *;lia|
  exact HDU|lia|peak_guard])
 end.
Ltac peak_finish :=
 lazymatch goal with H:inputs_bounded _ _ _ _ _ _ _ ?s|-_=>
 unfold normal_record,atomic_record,step_record,app_record;
 eapply record_local_peak with(s:=s);
 [exact H|
  cbn[output_size encode_atomic atomic_result_size forget_atomic]in *;
  unfold normal_size,atomic_size,step_size in *;
  cbn[forget_atomic encodeN encodeA encodeW code_size]in *;nia|
  cbn[fields_volume fold_right];unfold optional;rewrite ?output_encoding_size;
  cbn[code_size output_size]in *;lia|lia|
  repeat first[apply child_local;assumption|constructor]]
 end.

Theorem substitution_successful_peak stage ap : AppRunInflates ap -> AppPeak stage ap ->
 (forall d m n t u du out C s,
 outcome(@subN_run_with stage ap d m n t u du)=Some out ->
 normal_size out<=C -> normal_size du<=C -> C<=s ->
 inputs_bounded stage m n(encodingSize t)(normal_size d)(encodingSize u)(normal_size du)s ->
 PeakWork(run_peak(@subN_run_with stage ap d m n t u du)s)
   (@subN_run_with stage ap d m n t u du)) /\
 (forall d m n t u du out C s,
 outcome(@subA_run_with stage ap d m n t u du)=Some out ->
 atomic_result_size out<=C -> normal_size du<=C -> C<=s ->
 inputs_bounded stage m n(encodingSize t)(atomic_size d)(encodingSize u)(normal_size du)s ->
 PeakWork(run_peak(@subA_run_with stage ap d m n t u du)s)
   (@subA_run_with stage ap d m n t u du)) /\
 (forall d m n t u du out C s,
 outcome(@subW_run_with stage ap d m n t u du)=Some out ->
 step_size out<=C -> normal_size du<=C -> C<=s ->
 inputs_bounded stage m n(encodingSize t)(step_size d)(encodingSize u)(normal_size du)s ->
 PeakWork(run_peak(@subW_run_with stage ap d m n t u du)s)
   (@subW_run_with stage ap d m n t u du)).
Proof.
 intros HGrow HApp;apply certificates_induction.
 - intros a IH m n t u du out C s HO HC HDC HCS H;peak_setup.
   cbn[subN_run_with]in HO|-*.
   destruct(outcome(subA_run_with stage ap a t u du))as[[a'|q]|]eqn:EA;
     peak_success HO;inversion HO;subst out;cbn[option_map].
   + peak_child IH (@subA_run_with stage ap a m n t u du)(@inl ACert NCert a')EA;peak_finish.
   + peak_child IH (@subA_run_with stage ap a m n t u du)(@inr ACert NCert q)EA;peak_finish.
 - intros da IHA db IHB m n t u du out C s HO HC HDC HCS H;peak_setup.
   destruct t;cbn[subN_run_with]in HO|-*;peak_success HO.
   destruct(outcome(subN_run_with stage ap da t1 u du))as[da'|]eqn:EA;peak_success HO.
   destruct(outcome(@subN_run_with stage ap db (S m)n t2 u du))as[db'|]eqn:EB;peak_success HO.
   inversion HO;subst out;cbn[pair_out].
   peak_child IHA (@subN_run_with stage ap da m n t1 u du)da' EA.
   peak_child IHB (@subN_run_with stage ap db (S m)n t2 u du)db' EB;peak_finish.
 - intros w IHW q IHQ m n t u du out C s HO HC HDC HCS H;peak_setup.
   pose proof(target_data w _ t s ltac:(unfold normal_size in Hd;cbn[encodeN code_size]in Hd;lia)Ht)
     as[HCharge[HE HT]].
   cbn[subN_run_with]in HO|-*.
   destruct(witness_target_costed t w)as[v charge]eqn:ET;
     cbn[fst snd]in HCharge,HE,HT;destruct v as[v|];peak_success HO.
   assert(HV:encodingSize v<=primitive_envelope s)by(apply HT;reflexivity).
   destruct(outcome(subW_run_with stage ap w t u du))as[w'|]eqn:EW;peak_success HO.
   destruct(outcome(subN_run_with stage ap q v u du))as[q'|]eqn:EQ;peak_success HO.
   inversion HO;subst out;cbn[pair_out].
   peak_child IHW (@subW_run_with stage ap w m n t u du)w' EW.
   peak_child IHQ (@subN_run_with stage ap q m n v u du)q' EQ;peak_finish.
 - intros m n t u du out C s HO HC HDC HCS H;peak_setup.
   destruct t;cbn[subA_run_with]in HO|-*;peak_success HO.
   inversion HO;subst out;peak_finish.
 - intros m n t u du out C s HO HC HDC HCS H;peak_setup.
   destruct t;cbn[subA_run_with]in HO|-*;peak_success HO.
   destruct(cut_variable m n f);inversion HO;subst out;peak_finish.
 - intros da IHA db IHB m n t u du out C s HO HC HDC HCS H;peak_setup.
   destruct t;cbn[subA_run_with]in HO|-*;peak_success HO.
   destruct(outcome(subN_run_with stage ap da t1 u du))as[da'|]eqn:EA;peak_success HO.
   destruct(outcome(@subN_run_with stage ap db (S m)n t2 u du))as[db'|]eqn:EB;peak_success HO.
   inversion HO;subst out;cbn[pair_out].
   peak_child IHA (@subN_run_with stage ap da m n t1 u du)da' EA.
   peak_child IHB (@subN_run_with stage ap db (S m)n t2 u du)db' EB;peak_finish.
 - intros df IHF dx IHX m n t u du out C s HO HC HDC HCS H;peak_setup.
   destruct t;cbn[subA_run_with]in HO|-*;peak_success HO.
   destruct(outcome(subA_run_with stage ap df t1 u du))as[[a'|q]|]eqn:EF;
   destruct(outcome(subN_run_with stage ap dx t2 u du))as[qx|]eqn:EX;peak_success HO.
   + inversion HO;subst out;cbn[pair_out].
     peak_child IHF (@subA_run_with stage ap df m n t1 u du)(@inl ACert NCert a')EF.
     peak_child IHX (@subN_run_with stage ap dx m n t2 u du)qx EX;peak_finish.
   + pose proof(subst_data m n t1 u s Hm ltac:(cbn[encodingSize]in Ht;lia)Hu)as[HF CF].
     pose proof(subst_data m n t2 u s Hm ltac:(cbn[encodingSize]in Ht;lia)Hu)as[HX CX].
     destruct(subst_at_costed m n t1 u)as[f' cf]eqn:ESF;
     destruct(subst_at_costed m n t2 u)as[x' cx]eqn:ESX;
       cbn[fst snd]in HF,CF,HX,CX.
     destruct(outcome(ap(m+n)q f' x' qx))as[q'|]eqn:EQ;peak_success HO.
     inversion HO;subst out;cbn[option_map].
     cbn[atomic_result_size]in HC.
     pose proof(HGrow(m+n)q f' x' qx q' EQ)as HG.
     peak_child IHF (@subA_run_with stage ap df m n t1 u du)(@inr ACert NCert q)EF.
     peak_child IHX (@subN_run_with stage ap dx m n t2 u du)qx EX.
     assert(HCallback:PeakWork(run_peak(ap(m+n)q f' x' qx)(primitive_envelope s))
       (ap(m+n)q f' x' qx)).
     { eapply HApp with(out:=q')(C:=C);[exact EQ|exact HC|lia|lia|peak_guard]. }
     peak_finish.
 - intros da IHA dx IHX m n t u du out C s HO HC HDC HCS H;peak_setup.
   destruct t;cbn[subW_run_with]in HO|-*;peak_success HO.
   destruct t1;peak_success HO.
   destruct(outcome(subN_run_with stage ap da t1_1 u du))as[da'|]eqn:EA;peak_success HO.
   destruct(outcome(subN_run_with stage ap dx t2 u du))as[qx|]eqn:EX;peak_success HO.
   inversion HO;subst out;cbn[pair_out].
   peak_child IHA (@subN_run_with stage ap da m n t1_1 u du)da' EA.
   peak_child IHX (@subN_run_with stage ap dx m n t2 u du)qx EX;peak_finish.
 - intros w IH m n t u du out C s HO HC HDC HCS H;peak_setup.
   destruct t;cbn[subW_run_with]in HO|-*;peak_success HO.
   destruct(outcome(subW_run_with stage ap w t1 u du))as[w'|]eqn:EW;peak_success HO.
   inversion HO;subst out;cbn[option_map].
   peak_child IH (@subW_run_with stage ap w m n t1 u du)w' EW;peak_finish.
Qed.

Theorem application_successful_peak stage lower sb : lower<=stage ->
 SubPeak lower sb -> AppPeak stage(app_run stage sb).
Proof.
 intros Hlower HS n d;revert n;induction d as[a|da IHA db IHB|w q IH];
 intros n f u du out C s HO HC HDC HCS H;peak_setup;
 cbn[app_run app_run_with]in HO|-*.
 - peak_success HO;inversion HO;subst out;peak_finish.
 - destruct f;peak_success HO.
   destruct(outcome(sb 0 n db f2 u du))as[q|]eqn:EQ;peak_success HO.
   inversion HO;subst out;cbn[option_map].
   peak_child HS (sb 0 n db f2 u du)q EQ;peak_finish.
 - pose proof(target_data w _ f s ltac:(unfold normal_size in Hd;cbn[encodeN code_size]in Hd;lia)Ht)
     as[HCharge[HE HT]].
   destruct(witness_target_costed f w)as[g charge]eqn:ET;
     cbn[fst snd]in HCharge,HE,HT;destruct g as[g|];peak_success HO.
   assert(HG:encodingSize g<=primitive_envelope s)by(apply HT;reflexivity).
   destruct(outcome(app_run_with stage sb q g u du))as[q'|]eqn:EQ;peak_success HO.
   inversion HO;subst out;cbn[option_map].
   peak_child IH (@app_run_with stage sb q n g u du)q' EQ;peak_finish.
Qed.

Lemma apply_run_inflates stage : AppRunInflates(apply_run stage).
Proof.
 intros n d f u du out H;rewrite apply_run_erasure in H.
 exact(proj1(PositiveNormalizationCertificateGrowth.PositiveNormalizationCertificateGrowth.workers_inflation stage)_ _ _ _ _ _ H).
Qed.

Theorem workers_successful_peak stage :
 AppPeak stage(apply_run stage) /\ SubPeak stage(substitute_run stage).
Proof.
 induction stage as[|r[HA HS]].
 - assert(HReject:AppPeak 0 reject_run)by(intros n d f u du out C s H;discriminate H).
   assert(HInfl:AppRunInflates reject_run)by(intros n d f u du out H;discriminate H).
   split;[exact HReject|].
   intros m n d;exact(proj1(substitution_successful_peak 0 reject_run HInfl HReject)d m n).
 - assert(HApp:AppPeak(S r)(apply_run(S r))).
   { apply(application_successful_peak(S r)r);[lia|exact HS]. }
   split;[exact HApp|].
   intros m n d;exact(proj1(substitution_successful_peak(S r)(apply_run(S r))(apply_run_inflates(S r))HApp)d m n).
Qed.

Theorem substitution_all_successful_peak stage :
 (forall d m n t u du out C s,
 outcome(@subN_run_with stage(apply_run stage)d m n t u du)=Some out ->
 normal_size out<=C -> normal_size du<=C -> C<=s ->
 inputs_bounded stage m n(encodingSize t)(normal_size d)(encodingSize u)(normal_size du)s ->
 PeakWork(run_peak(@subN_run_with stage(apply_run stage)d m n t u du)s)
   (@subN_run_with stage(apply_run stage)d m n t u du)) /\
 (forall d m n t u du out C s,
 outcome(@subA_run_with stage(apply_run stage)d m n t u du)=Some out ->
 atomic_result_size out<=C -> normal_size du<=C -> C<=s ->
 inputs_bounded stage m n(encodingSize t)(atomic_size d)(encodingSize u)(normal_size du)s ->
 PeakWork(run_peak(@subA_run_with stage(apply_run stage)d m n t u du)s)
   (@subA_run_with stage(apply_run stage)d m n t u du)) /\
 (forall d m n t u du out C s,
 outcome(@subW_run_with stage(apply_run stage)d m n t u du)=Some out ->
 step_size out<=C -> normal_size du<=C -> C<=s ->
 inputs_bounded stage m n(encodingSize t)(step_size d)(encodingSize u)(normal_size du)s ->
 PeakWork(run_peak(@subW_run_with stage(apply_run stage)d m n t u du)s)
   (@subW_run_with stage(apply_run stage)d m n t u du)).
Proof.
 exact(substitution_successful_peak stage(apply_run stage)(apply_run_inflates stage)
   (proj1(workers_successful_peak stage))).
Qed.

End PositiveNormalizationSuccessfulPeaks.

Print Assumptions PositiveNormalizationSuccessfulPeaks.substitution_successful_peak.
Print Assumptions PositiveNormalizationSuccessfulPeaks.application_successful_peak.
Print Assumptions PositiveNormalizationSuccessfulPeaks.workers_successful_peak.
Print Assumptions PositiveNormalizationSuccessfulPeaks.substitution_all_successful_peak.
