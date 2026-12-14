(** Complete recorded resources for raw stage-one substitution and stage-two
    application. Certificate depth and current syntax remain separate in the
    worker induction. Accumulated history is used only in the final summation.
    None, eager siblings and actual primitive charges are retained. This does
    not bound native auxiliary witnesses, serialization time or bit runtime. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
 PositiveNormalizationCertificates PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds PositiveNormalizationStratified
 PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecutionEnvelope PositiveNormalizationCallBounds
 PositiveNormalizationTraceBounds PositiveNormalizationPeakEnvelope
 PositiveNormalizationFrameBounds PositiveNormalizationBaseResourceBounds
 PositiveNormalizationNextResources.

Module PositiveNormalizationNextResourceBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationStratified.PositiveNormalizationStratified
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution.PositiveNormalizationExecution
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
 PositiveNormalizationCallBounds.PositiveNormalizationCallBounds
 PositiveNormalizationTraceBounds.PositiveNormalizationTraceBounds
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope
 PositiveNormalizationFrameBounds.PositiveNormalizationFrameBounds
 PositiveNormalizationBaseResourceBounds.PositiveNormalizationBaseResourceBounds
 PositiveNormalizationNextResources.PositiveNormalizationNextResources.

Definition next_input_cap s := s+next_certificate_cap s+1.
Definition next_resource_cap s :=
 peak_cap(2*next_certificate_cap s+2*s+4)(next_input_cap s).

Theorem next_resources_from_peak_work A(enc:A->code)(r:run A)k s :
 1<=s -> k<=s -> PeakWork(next_peak k s(next_input_cap s))r ->
 main_calls r<=next_certificate_cap s ->
 output_size enc(outcome r)<=next_certificate_cap s+4 ->
 run_resource enc r<=next_resource_cap s /\
 code_size(encode_history(execution r))<=next_resource_cap s.
Proof.
 intros HS HK HP HC HO.
 assert(HB:1<=next_input_cap s)by(unfold next_input_cap;lia).
 assert(HQB:next_certificate_cap s<=next_input_cap s)by(unfold next_input_cap;lia).
 assert(HBP:next_input_cap s<=next_peak k s(next_input_cap s))by apply peak_cap_input.
 assert(HO':output_size enc(outcome r)<=4*next_input_cap s*next_input_cap s+4)by nia.
 destruct(run_resources_from_peak_work A enc r (next_certificate_cap s)(next_input_cap s)
   (next_peak k s(next_input_cap s)) HB HQB HBP HP HC HO')as[HR HE].
 assert(HCap:primitive_envelope(next_peak k s(next_input_cap s))<=next_resource_cap s).
 { unfold next_peak,next_resource_cap;rewrite <-peak_cap_succ;apply peak_cap_depth_mono;lia. }
 split;lia.
Qed.

Ltac next_resource_setup :=
 lazymatch goal with H:inputs_bounded _ _ _ _ _ _ _ ?s|-_=>
 pose proof H as HI;unfold inputs_bounded in HI;
 destruct HI as[HS[Hstage[Hm[Hn[Ht[Hd[Hu Hdu]]]]]]];
 assert(HCap:s<=next_input_cap s)by(unfold next_input_cap;lia);
 assert(HQ:next_certificate_cap s<=next_input_cap s)by(unfold next_input_cap;lia)
 end.

Theorem substitution_one_resources :
 (forall d m n t u du s,
 inputs_bounded 1 m n(encodingSize t)(normal_size d)(encodingSize u)(normal_size du)s ->
 run_resource encodeN(substitute_run 1 m n d t u du)<=next_resource_cap s /\
 code_size(encode_history(execution(substitute_run 1 m n d t u du)))<=next_resource_cap s) /\
 (forall d m n t u du s,
 inputs_bounded 1 m n(encodingSize t)(atomic_size d)(encodingSize u)(normal_size du)s ->
 run_resource encode_atomic(@subA_run_with 1(apply_run 1)d m n t u du)<=next_resource_cap s /\
 code_size(encode_history(execution(@subA_run_with 1(apply_run 1)d m n t u du)))<=next_resource_cap s) /\
 (forall d m n t u du s,
 inputs_bounded 1 m n(encodingSize t)(step_size d)(encodingSize u)(normal_size du)s ->
 run_resource encodeW(@subW_run_with 1(apply_run 1)d m n t u du)<=next_resource_cap s /\
 code_size(encode_history(execution(@subW_run_with 1(apply_run 1)d m n t u du)))<=next_resource_cap s).
Proof.
 split;[|split];intros d m n t u du s H;next_resource_setup.
 - eapply next_resources_from_peak_work with(k:=normal_size d);try assumption.
   + apply substitution_one_peak_work;try assumption.
     eapply inputs_bounded_mono;[exact H|exact HCap].
   + eapply Nat.le_trans;[apply substitution_one_calls|].
     now apply next_certificate_bound.
   + exact(proj1 one_run_outputs d m n t u du s HS Hd Hdu).
 - eapply next_resources_from_peak_work with(k:=atomic_size d);try assumption.
   + apply substitution_one_peak_work;try assumption.
     eapply inputs_bounded_mono;[exact H|exact HCap].
   + eapply Nat.le_trans;[apply substitution_one_calls|].
     now apply next_certificate_bound.
   + exact(proj1(proj2 one_run_outputs)d m n t u du s HS Hd Hdu).
 - eapply next_resources_from_peak_work with(k:=step_size d);try assumption.
   + apply substitution_one_peak_work;try assumption.
     eapply inputs_bounded_mono;[exact H|exact HCap].
   + eapply Nat.le_trans;[apply substitution_one_calls|].
     now apply next_certificate_bound.
   + exact(proj2(proj2 one_run_outputs)d m n t u du s HS Hd Hdu).
Qed.

Theorem application_two_resources df n(f u:Term nat n)du s :
 inputs_bounded 2 0 n(encodingSize f)(normal_size df)(encodingSize u)(normal_size du)s ->
 run_resource encodeN(apply_run 2 n df f u du)<=next_resource_cap s /\
 code_size(encode_history(execution(apply_run 2 n df f u du)))<=next_resource_cap s.
Proof.
 intro H;next_resource_setup.
 eapply next_resources_from_peak_work with(k:=normal_size df);try assumption.
 - apply application_two_peak_work;try assumption.
   eapply inputs_bounded_mono;[exact H|exact HCap].
 - eapply Nat.le_trans;[apply application_two_calls|].
   now apply next_certificate_bound.
 - now apply two_run_output.
Qed.

Lemma next_certificate_exponential s : 1<=s ->
 next_certificate_cap s<=2^(3*s*s).
Proof.
 intro HS;unfold next_certificate_cap.
 assert(HBase:4*s<=2^(s+2)).
 { rewrite Nat.pow_add_r;cbn[Nat.pow];pose proof(successor_power_two s);nia. }
 eapply Nat.le_trans;[apply Nat.pow_le_mono_l;exact HBase|].
 rewrite <-Nat.pow_mul_r;apply Nat.pow_le_mono_r;nia.
Qed.

Theorem next_resource_cap_elementary s : 1<=s ->
 next_resource_cap s<=2^(2^(2^(3*s*s+7))).
Proof.
 intro HS;unfold next_resource_cap.
 eapply Nat.le_trans;[apply peak_cap_elementary|].
 apply Nat.pow_le_mono_r;[lia|];apply Nat.pow_le_mono_r;[lia|].
 pose proof(next_certificate_large s HS)as HQ.
 pose proof(next_certificate_exponential s HS)as HE.
 unfold next_input_cap.
 eapply Nat.le_trans with(m:=128*next_certificate_cap s);[nia|].
 rewrite Nat.pow_add_r;change(128*next_certificate_cap s<=2^(3*s*s)*128);nia.
Qed.

Corollary substitution_one_resources_elementary :
 (forall d m n t u du s,
 inputs_bounded 1 m n(encodingSize t)(normal_size d)(encodingSize u)(normal_size du)s ->
 run_resource encodeN(substitute_run 1 m n d t u du)<=2^(2^(2^(3*s*s+7))) /\
 code_size(encode_history(execution(substitute_run 1 m n d t u du)))<=2^(2^(2^(3*s*s+7)))) /\
 (forall d m n t u du s,
 inputs_bounded 1 m n(encodingSize t)(atomic_size d)(encodingSize u)(normal_size du)s ->
 run_resource encode_atomic(@subA_run_with 1(apply_run 1)d m n t u du)<=2^(2^(2^(3*s*s+7))) /\
 code_size(encode_history(execution(@subA_run_with 1(apply_run 1)d m n t u du)))<=2^(2^(2^(3*s*s+7)))) /\
 (forall d m n t u du s,
 inputs_bounded 1 m n(encodingSize t)(step_size d)(encodingSize u)(normal_size du)s ->
 run_resource encodeW(@subW_run_with 1(apply_run 1)d m n t u du)<=2^(2^(2^(3*s*s+7))) /\
 code_size(encode_history(execution(@subW_run_with 1(apply_run 1)d m n t u du)))<=2^(2^(2^(3*s*s+7)))).
Proof.
 split;[|split];intros d m n t u du s H;
 assert(HS:1<=s)by(unfold inputs_bounded in H;tauto);
 pose proof(next_resource_cap_elementary s HS)as HC.
 - destruct(proj1 substitution_one_resources d m n t u du s H)as[HR HE];split;lia.
 - destruct(proj1(proj2 substitution_one_resources)d m n t u du s H)as[HR HE];split;lia.
 - destruct(proj2(proj2 substitution_one_resources)d m n t u du s H)as[HR HE];split;lia.
Qed.

Corollary application_two_resources_elementary df n(f u:Term nat n)du s :
 inputs_bounded 2 0 n(encodingSize f)(normal_size df)(encodingSize u)(normal_size du)s ->
 run_resource encodeN(apply_run 2 n df f u du)<=2^(2^(2^(3*s*s+7))) /\
 code_size(encode_history(execution(apply_run 2 n df f u du)))<=2^(2^(2^(3*s*s+7))).
Proof.
 intro H;assert(HS:1<=s)by(unfold inputs_bounded in H;tauto).
 destruct(application_two_resources df n f u du s H)as[HR HE].
 pose proof(next_resource_cap_elementary s HS);split;lia.
Qed.

End PositiveNormalizationNextResourceBounds.
Print Assumptions PositiveNormalizationNextResourceBounds.substitution_one_resources.
Print Assumptions PositiveNormalizationNextResourceBounds.application_two_resources.
Print Assumptions PositiveNormalizationNextResourceBounds.next_resource_cap_elementary.
Print Assumptions PositiveNormalizationNextResourceBounds.substitution_one_resources_elementary.
Print Assumptions PositiveNormalizationNextResourceBounds.application_two_resources_elementary.
