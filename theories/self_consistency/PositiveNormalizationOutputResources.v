(** All-stage resources relative to the actual successful returned certificate.
    The independent numerical cap bounds inputs and returned data. This is not
    an input-only estimate, an admission/domain predicate, or a runtime bound. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
 PositiveNormalizationCertificates PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds PositiveNormalizationStratified
 PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecutionEnvelope PositiveNormalizationTraceBounds
 PositiveNormalizationPeakEnvelope PositiveNormalizationFrameBounds
 PositiveNormalizationBaseResourceBounds PositiveNormalizationOutputCalls
 PositiveNormalizationSuccessfulPeaks.

Module PositiveNormalizationOutputResources.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationStratified.PositiveNormalizationStratified
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution.PositiveNormalizationExecution
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
 PositiveNormalizationTraceBounds.PositiveNormalizationTraceBounds
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope
 PositiveNormalizationFrameBounds.PositiveNormalizationFrameBounds
 PositiveNormalizationBaseResourceBounds.PositiveNormalizationBaseResourceBounds
 PositiveNormalizationOutputCalls.PositiveNormalizationOutputCalls
 PositiveNormalizationSuccessfulPeaks.PositiveNormalizationSuccessfulPeaks.

Definition successful_calls stage s := (S s)^(2*stage+2).
Definition successful_cap stage s :=
 peak_cap(3*successful_calls stage s+5)(s+successful_calls stage s+1).

Theorem successful_resources_from_peak A(enc:A->code)(r:run A)stage s :
 1<=s ->PeakWork(run_peak r s)r ->main_calls r<=successful_calls stage s ->
 output_size enc(outcome r)<=s+4 ->
 run_resource enc r<=successful_cap stage s /\
 code_size(encode_history(execution r))<=successful_cap stage s.
Proof.
 intros HS HP HC HO;set(B:=successful_calls stage s);fold B in HC.
 set(T:=s+B+1);set(C:=peak_cap(3*B+3)T).
 assert(HT:1<=T)by(unfold T;lia).
 assert(HBT:B<=T)by(unfold T;lia).
 assert(HTC:T<=C)by apply peak_cap_input.
 assert(HPC:PeakWork C r).
 { eapply peak_work_mono;[|exact HP];unfold run_peak,C;apply peak_cap_mono;unfold T;lia. }
 assert(HO':output_size enc(outcome r)<=4*T*T+4)by(unfold T;nia).
 destruct(run_resources_from_peak_work A enc r B T C HT HBT HTC HPC HC HO')as[HR HE].
 assert(HCap:primitive_envelope C<=successful_cap stage s).
 { unfold C,successful_cap;fold B T;rewrite <-peak_cap_succ;apply peak_cap_depth_mono;lia. }
 split;lia.
Qed.

Lemma calls_power_bound stage size s :size<=s ->
 (S size)^(2*stage+2)<=successful_calls stage s.
Proof. intro H;apply Nat.pow_le_mono_l;lia. Qed.

Theorem application_successful_resources stage n d(f u:Term nat n)du out s :
 outcome(apply_run stage n d f u du)=Some out ->normal_size out<=s ->
 inputs_bounded stage 0 n(encodingSize f)(normal_size d)(encodingSize u)(normal_size du)s ->
 run_resource encodeN(apply_run stage n d f u du)<=successful_cap stage s /\
 code_size(encode_history(execution(apply_run stage n d f u du)))<=successful_cap stage s.
Proof.
 intros HO HC HI;pose proof HI as H;unfold inputs_bounded in H.
 destruct H as[HS[Hstage[Hm[Hn[Ht[Hd[Hu Hdu]]]]]]].
 eapply successful_resources_from_peak;[exact HS| | |].
 - exact(proj1(workers_successful_peak stage)_ _ _ _ _ _ s s HO HC Hdu (Nat.le_refl _)HI).
 - eapply Nat.le_trans;[apply application_output_calls;exact HO|].
   eapply Nat.le_trans with(m:=(S s)^(2*stage+1));[apply Nat.pow_le_mono_l;lia|].
   apply Nat.pow_le_mono_r;lia.
 - rewrite HO;cbn[output_size];change(2+normal_size out<=s+4);lia.
Qed.

Lemma substitute_run_equation stage m n d t u du :
 substitute_run stage m n d t u du=@subN_run_with stage(apply_run stage)d m n t u du.
Proof. destruct stage;reflexivity. Qed.

Theorem substitution_successful_resources stage :
 (forall d m n t u du out s,
 outcome(@subN_run_with stage(apply_run stage)d m n t u du)=Some out ->normal_size out<=s ->
 inputs_bounded stage m n(encodingSize t)(normal_size d)(encodingSize u)(normal_size du)s ->
 run_resource encodeN(@subN_run_with stage(apply_run stage)d m n t u du)<=successful_cap stage s /\
 code_size(encode_history(execution(@subN_run_with stage(apply_run stage)d m n t u du)))<=successful_cap stage s) /\
 (forall d m n t u du out s,
 outcome(@subA_run_with stage(apply_run stage)d m n t u du)=Some out ->atomic_result_size out<=s ->
 inputs_bounded stage m n(encodingSize t)(atomic_size d)(encodingSize u)(normal_size du)s ->
 run_resource encode_atomic(@subA_run_with stage(apply_run stage)d m n t u du)<=successful_cap stage s /\
 code_size(encode_history(execution(@subA_run_with stage(apply_run stage)d m n t u du)))<=successful_cap stage s) /\
 (forall d m n t u du out s,
 outcome(@subW_run_with stage(apply_run stage)d m n t u du)=Some out ->step_size out<=s ->
 inputs_bounded stage m n(encodingSize t)(step_size d)(encodingSize u)(normal_size du)s ->
 run_resource encodeW(@subW_run_with stage(apply_run stage)d m n t u du)<=successful_cap stage s /\
 code_size(encode_history(execution(@subW_run_with stage(apply_run stage)d m n t u du)))<=successful_cap stage s).
Proof.
 split;[|split];intros d m n t u du out s HO HC HI;
 pose proof HI as H;unfold inputs_bounded in H;
 destruct H as[HS[Hstage[Hm[Hn[Ht[Hd[Hu Hdu]]]]]]];
 eapply successful_resources_from_peak;try exact HS.
 - exact(proj1(substitution_all_successful_peak stage)d m n t u du out s s HO HC Hdu (Nat.le_refl _)HI).
 - pose proof(substitution_output_calls stage m n d t u du out
     ltac:(rewrite substitute_run_equation;exact HO))as HCalls.
   rewrite substitute_run_equation in HCalls.
   eapply Nat.le_trans;[exact HCalls|now apply calls_power_bound].
 - rewrite HO;cbn[output_size];change(2+normal_size out<=s+4);lia.
 - exact(proj1(proj2(substitution_all_successful_peak stage))d m n t u du out s s HO HC Hdu (Nat.le_refl _)HI).
 - eapply Nat.le_trans;[apply atomic_output_calls;exact HO|now apply calls_power_bound].
 - rewrite HO;destruct out as[a|q].
   + change(4+atomic_size a<=s+4);change(atomic_size a<=s)in HC;lia.
   + change(4+normal_size q<=s+4);change(normal_size q<=s)in HC;lia.
 - exact(proj2(proj2(substitution_all_successful_peak stage))d m n t u du out s s HO HC Hdu (Nat.le_refl _)HI).
 - eapply Nat.le_trans;[apply step_output_calls;exact HO|now apply calls_power_bound].
 - rewrite HO;cbn[output_size];change(2+step_size out<=s+4);lia.
Qed.

Lemma successful_calls_exponential stage s :stage<=s ->
 successful_calls stage s<=2^(2*(S s)^2).
Proof.
 intro HR;unfold successful_calls.
 eapply Nat.le_trans with(m:=(2^(S s))^(2*stage+2)).
 - apply Nat.pow_le_mono_l;pose proof(successor_power_two(S s));lia.
 - rewrite <-Nat.pow_mul_r;apply Nat.pow_le_mono_r;[lia|];cbn[Nat.pow];nia.
Qed.

Theorem successful_cap_elementary stage s :stage<=s ->1<=s ->
 successful_cap stage s<=2^(2^(2^(2*(S s)^2+10))).
Proof.
 intros HR HS;unfold successful_cap.
 eapply Nat.le_trans;[apply peak_cap_elementary|].
 apply Nat.pow_le_mono_r;[lia|];apply Nat.pow_le_mono_r;[lia|].
 pose proof(successful_calls_exponential stage s HR)as HB.
 set(a:=2*(S s)^2);fold a in HB.
 assert(HA:s<=a)by(unfold a;cbn[Nat.pow];nia).
 pose proof(successor_power_two a)as HPos.
 assert(HSA:s<=2^a)by lia.
 replace(2*(S s)^2+10)with(a+10)by reflexivity.
 rewrite Nat.pow_add_r;change(2^10)with 1024;nia.
Qed.

End PositiveNormalizationOutputResources.
Print Assumptions PositiveNormalizationOutputResources.successful_resources_from_peak.
Print Assumptions PositiveNormalizationOutputResources.application_successful_resources.
Print Assumptions PositiveNormalizationOutputResources.substitution_successful_resources.
Print Assumptions PositiveNormalizationOutputResources.successful_cap_elementary.
