(** Complete recorded resources for literal stage-zero substitution and
    stage-one application. Separate peak syntax, raw call and returned-data
    bounds are combined only after the worker analysis. Every raw outcome,
    including failure, is retained. These bounds do not charge serialization
    time or bit operations, nor bound native auxiliary proof witnesses. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
 PositiveNormalizationCertificates PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds
 PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecutionEnvelope PositiveNormalizationCallBounds
 PositiveNormalizationTraceBounds PositiveNormalizationPeakEnvelope
 PositiveNormalizationFrameBounds PositiveNormalizationBaseResources.

Module PositiveNormalizationBaseResourceBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution.PositiveNormalizationExecution
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
 PositiveNormalizationCallBounds.PositiveNormalizationCallBounds
 PositiveNormalizationTraceBounds.PositiveNormalizationTraceBounds
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope
 PositiveNormalizationFrameBounds.PositiveNormalizationFrameBounds
 PositiveNormalizationBaseResources.PositiveNormalizationBaseResources.

Definition base_resource_cap k s := peak_cap(2*k+2)s.

Lemma base_resource_cap_local k s :
 primitive_envelope(base_peak k s)=base_resource_cap k s.
Proof.
 unfold base_peak,base_resource_cap;rewrite <-peak_cap_succ.
 f_equal;lia.
Qed.

Lemma accumulated_resource_polynomial k s C :
 k<=s -> s<=C -> 1<=C ->
 k*(1+2*C)+4*s*s+4<=primitive_envelope C.
Proof. intros;unfold primitive_envelope;cbn[Nat.pow];nia. Qed.

Lemma encoded_history_polynomial k C :
 k<=C -> 1<=C -> k*(6+2*C)<=primitive_envelope C.
Proof. intros;unfold primitive_envelope;cbn[Nat.pow];nia. Qed.

Theorem run_resources_from_peak_work A (enc:A->code)(r:run A) k s C :
 1<=s -> k<=s -> s<=C -> PeakWork C r -> main_calls r<=k ->
 output_size enc(outcome r)<=4*s*s+4 ->
 run_resource enc r<=primitive_envelope C /\
 code_size(encode_history(execution r))<=primitive_envelope C.
Proof.
 intros HS HK HSC[HP HC]HN HO;split.
 - pose proof(run_resource_peak_bound A enc r C C HP HC)as HR.
   pose proof(accumulated_resource_polynomial k s C HK HSC ltac:(lia));nia.
 - pose proof(encoded_history_peak_bound(execution r)C HP)as HE.
   pose proof(encoded_history_polynomial k C ltac:(lia)ltac:(lia)).
   unfold main_calls in HN;nia.
Qed.

Theorem run_resources_at_depth A (enc:A->code)(r:run A) k s :
 1<=s -> k<=s -> PeakWork(base_peak k s)r -> main_calls r<=k ->
 output_size enc(outcome r)<=4*s*s+4 ->
 run_resource enc r<=base_resource_cap k s /\
 code_size(encode_history(execution r))<=base_resource_cap k s.
Proof.
 intros HS HK HP HN HO;rewrite <-base_resource_cap_local.
 eapply run_resources_from_peak_work;try eassumption.
 apply peak_cap_input.
Qed.

Theorem substitution_zero_resources d m n t u du s :
 inputs_bounded 0 m n(encodingSize t)(normal_size d)(encodingSize u)(normal_size du)s ->
 run_resource encodeN(substitute_run 0 m n d t u du)<=base_resource_cap(normal_size d)s /\
 code_size(encode_history(execution(substitute_run 0 m n d t u du)))<=
   base_resource_cap(normal_size d)s.
Proof.
 intro H;pose proof H as HI;unfold inputs_bounded in HI.
 destruct HI as[HS[Hstage[Hm[Hn[Ht[Hd[Hu Hdu]]]]]]].
 apply run_resources_at_depth;try assumption.
 - now apply substitution_zero_peak_work.
 - apply substitution_zero_calls.
 - exact(proj1 zero_run_outputs d m n t u du s Hd Hdu).
Qed.

Theorem application_one_resources df n (f u:Term nat n) du s :
 inputs_bounded 1 0 n(encodingSize f)(normal_size df)(encodingSize u)(normal_size du)s ->
 run_resource encodeN(apply_run 1 n df f u du)<=base_resource_cap(normal_size df)s /\
 code_size(encode_history(execution(apply_run 1 n df f u du)))<=
   base_resource_cap(normal_size df)s.
Proof.
 intro H;pose proof H as HI;unfold inputs_bounded in HI.
 destruct HI as[HS[Hstage[Hm[Hn[Ht[Hd[Hu Hdu]]]]]]].
 apply run_resources_at_depth;try assumption.
 - now apply application_one_peak_work.
 - apply application_one_calls.
 - now apply one_run_output.
Qed.

Theorem base_resource_cap_elementary k s : k<=s ->
 base_resource_cap k s<=2^(2^(7*s+9)).
Proof.
 intro H;unfold base_resource_cap;eapply Nat.le_trans;[apply peak_cap_elementary|].
 apply Nat.pow_le_mono_r;[lia|];apply Nat.pow_le_mono_r;lia.
Qed.

Corollary substitution_zero_resources_elementary d m n t u du s :
 inputs_bounded 0 m n(encodingSize t)(normal_size d)(encodingSize u)(normal_size du)s ->
 run_resource encodeN(substitute_run 0 m n d t u du)<=2^(2^(7*s+9)) /\
 code_size(encode_history(execution(substitute_run 0 m n d t u du)))<=2^(2^(7*s+9)).
Proof.
 intro H;destruct(substitution_zero_resources d m n t u du s H)as[HR HE].
 assert(HK:normal_size d<=s)by(unfold inputs_bounded in H;tauto).
 pose proof(base_resource_cap_elementary _ _ HK);split;lia.
Qed.

Corollary application_one_resources_elementary df n (f u:Term nat n) du s :
 inputs_bounded 1 0 n(encodingSize f)(normal_size df)(encodingSize u)(normal_size du)s ->
 run_resource encodeN(apply_run 1 n df f u du)<=2^(2^(7*s+9)) /\
 code_size(encode_history(execution(apply_run 1 n df f u du)))<=2^(2^(7*s+9)).
Proof.
 intro H;destruct(application_one_resources df n f u du s H)as[HR HE].
 assert(HK:normal_size df<=s)by(unfold inputs_bounded in H;tauto).
 pose proof(base_resource_cap_elementary _ _ HK);split;lia.
Qed.

End PositiveNormalizationBaseResourceBounds.
Print Assumptions PositiveNormalizationBaseResourceBounds.run_resources_from_peak_work.
Print Assumptions PositiveNormalizationBaseResourceBounds.substitution_zero_resources.
Print Assumptions PositiveNormalizationBaseResourceBounds.application_one_resources.
Print Assumptions PositiveNormalizationBaseResourceBounds.base_resource_cap_elementary.
Print Assumptions PositiveNormalizationBaseResourceBounds.substitution_zero_resources_elementary.
Print Assumptions PositiveNormalizationBaseResourceBounds.application_one_resources_elementary.
