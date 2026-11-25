(** Successful whole-source resources relative to an independent bound on
    the actual returned certificate. The unchanged producer and all original
    source fields are measured; the output cap is not source admission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes StructuralCodes
 CertificateSerialization ContextLookupCodes PositiveNormalizationCertificates
 PositiveNormalizationSerialization PositiveNormalizationSubstitutionBounds
 PositiveNormalizationSyntaxBounds PositiveNormalizationSourceCoverage
 PositiveNormalizationSourceInput PositiveNormalizationSourceExecution
 PositiveNormalizationSourceResourceBounds PositiveNormalizationExecutionTrace
 PositiveNormalizationExecutionAccounting PositiveNormalizationExecutionEnvelope
 PositiveNormalizationExecution PositiveNormalizationSuccessfulPeaks
 PositiveNormalizationPeakEnvelope PositiveNormalizationOutputResources.
Import ListNotations.

Module PositiveNormalizationSourceOutputResources.
Import NativeProofCodes.NativeProofCodes
 PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage
 PositiveNormalizationSourceInput.PositiveNormalizationSourceInput
 PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
 PositiveNormalizationSourceResourceBounds.PositiveNormalizationSourceResourceBounds
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
 PositiveNormalizationExecution.PositiveNormalizationExecution
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope
 PositiveNormalizationOutputResources.PositiveNormalizationOutputResources.

Fixpoint production_frames {n}(p:Certificate n) : nat :=
 match p with
 | SortRule _ | VariableRule _ _=>1
 | ProductRule _ _ _ _ p q | AbstractionRule _ _ _ _ p q |
   ApplicationRule _ _ _ _ p q=>1+production_frames p+production_frames q
 | ConversionRule _ _ _ _ p _ _=>1+production_frames p
 end.
Lemma production_frames_weight n(p:Certificate n) : production_frames p<=source_weight p.
Proof. induction p;cbn[production_frames source_weight];lia. Qed.

Definition frame_cap s C :=32*(s+C+1).
Definition SourceAppCap s C R := forall stage n df f u du out,
 stage<=2*s ->
 inputs_bounded stage 0 n(encodingSize f)(normal_size df)(encodingSize u)(normal_size du)(2*s+C+1) ->
 outcome(apply_run stage n df f u du)=Some out -> normal_size out<=C ->
 run_resource encodeN(apply_run stage n df f u du)<=R.

Lemma source_frame_linear n(G:Ctx nat n)(p:Certificate n)out local cs extra s C :
 source_input G p<=s ->normal_size out<=C ->local<=8*s+8 ->
 fields_volume extra<=4*s+1 ->
 run_resource encodeN(source_frame G p(Some out)local cs extra)<=frame_cap s C+children_resource cs.
Proof.
 intros HI HO HL HE;rewrite source_frame_resource.
 pose proof(nat_code_value_bound n);pose proof(context_encoding_bound _ G).
 pose proof(source_code_weight _ p).
 unfold source_input in HI;change(normal_size out<=C)in HO.
 cbn[output_size];fold(normal_size out);unfold frame_cap;lia.
Qed.
Lemma children_two(x y:run NCert) : children_resource[child x;child y]<=
 run_resource encodeN x+run_resource encodeN y.
Proof.
 pose proof(child_resource_bound _ encodeN x);pose proof(child_resource_bound _ encodeN y).
 cbn[children_resource fold_right];lia.
Qed.
Lemma children_three(x y z:run NCert) : children_resource[child x;child y;child z]<=
 run_resource encodeN x+run_resource encodeN y+run_resource encodeN z.
Proof.
 pose proof(child_resource_bound _ encodeN x);pose proof(child_resource_bound _ encodeN y).
 pose proof(child_resource_bound _ encodeN z);cbn[children_resource fold_right];lia.
Qed.

Ltac source_success H := cbn[source_frame wrap outcome pair_out]in H;try discriminate H.

Theorem source_successful_resource n(p:Certificate n) :
 forall G s C R out,source_input G p<=s ->outcome(produce_run G p)=Some out ->
 normal_size out<=C ->SourceAppCap s C R ->
 run_resource encodeN(produce_run G p)<=production_frames p*(frame_cap s C+R).
Proof.
 induction p as[k i|k i A|k A B a b p IHp q IHq|
 k A t B r p IHp q IHq|k f u A B p IHp q IHq|
 k t A B r p IHp q IHq e];intros G s C R out HI HO HC HW.
 - cbn[produce_run]in HO|-*;source_success HO;inversion HO;subst out.
   eapply Nat.le_trans;[eapply source_frame_linear;try eassumption;
     cbn[fields_volume fold_right];lia|].
   cbn[production_frames children_resource fold_right];lia.
 - cbn[produce_run]in HO|-*;source_success HO;inversion HO;subst out.
   eapply Nat.le_trans;[eapply source_frame_linear;try eassumption;
     cbn[fields_volume fold_right];lia|].
   cbn[production_frames children_resource fold_right];lia.
 - assert(HP:source_input G p<=s)by(unfold source_input in *;cbn[source_weight]in HI;lia).
   assert(HQ:source_input(G & A)q<=s).
   { pose proof(source_weight_positive _ p);unfold source_input in *;
     cbn[source_weight context_weight]in *;lia. }
   cbn[produce_run]in HO|-*.
   destruct(outcome(produce_run G p))as[dp|]eqn:EP;
   destruct(outcome(produce_run(G & A)q))as[dq|]eqn:EQ;source_success HO.
   inversion HO;subst out;cbn[pair_out].
   assert(HPout:normal_size dp<=C)by(change(5+normal_size dp+normal_size dq<=C)in HC;lia).
   assert(HQout:normal_size dq<=C)by(change(5+normal_size dp+normal_size dq<=C)in HC;lia).
   pose proof(IHp G s C R dp HP EP HPout HW)as HX.
   pose proof(IHq(G & A)s C R dq HQ EQ HQout HW)as HY.
   pose proof(children_two(produce_run G p)(produce_run(G & A)q))as HChildren.
   eapply Nat.le_trans;[eapply source_frame_linear;try eassumption;
     cbn[fields_volume fold_right];lia|].
   cbn[production_frames];nia.
 - assert(HP:source_input G p<=s)by(unfold source_input in *;cbn[source_weight]in HI;lia).
   assert(HQ:source_input(G & A)q<=s).
   { pose proof(source_weight_positive _ p);unfold source_input in *;
     cbn[source_weight context_weight]in *;lia. }
   cbn[produce_run]in HO|-*.
   destruct(outcome(produce_run G p))as[dp|]eqn:EP;
   destruct(outcome(produce_run(G & A)q))as[dq|]eqn:EQ;source_success HO.
   inversion HO;subst out;cbn[pair_out].
   assert(HPout:normal_size dp<=C)by(change(3+normal_size dp+normal_size dq<=C)in HC;lia).
   assert(HQout:normal_size dq<=C)by(change(3+normal_size dp+normal_size dq<=C)in HC;lia).
   pose proof(IHp G s C R dp HP EP HPout HW)as HX.
   pose proof(IHq(G & A)s C R dq HQ EQ HQout HW)as HY.
   pose proof(children_two(produce_run G p)(produce_run(G & A)q))as HChildren.
   eapply Nat.le_trans;[eapply source_frame_linear;try eassumption;
     cbn[fields_volume fold_right];lia|].
   cbn[production_frames];nia.
 - assert(HP:source_input G p<=s)by(unfold source_input in *;cbn[source_weight]in HI;lia).
   assert(HQ:source_input G q<=s)by(unfold source_input in *;cbn[source_weight]in HI;lia).
   cbn[produce_run]in HO|-*.
   destruct(outcome(produce_run G p))as[df|]eqn:EP;
   destruct(outcome(produce_run G q))as[du|]eqn:EQ;source_success HO.
   pose proof(PositiveNormalizationSuccessfulPeaks.PositiveNormalizationSuccessfulPeaks.apply_run_inflates
     (formation_budget G(Π A B))k df f u du out HO)as HGrow.
   assert(HPout:normal_size df<=C)by lia.
   assert(HQout:normal_size du<=C)by lia.
   pose proof(IHp G s C R df HP EP HPout HW)as HX.
   pose proof(IHq G s C R du HQ EQ HQout HW)as HY.
   assert(HStage:formation_budget G(Π A B)<=2*s).
   { pose proof(formation_budget_weight _ G(Π A B));unfold source_input in HI;
     cbn[source_weight]in HI;cbn[encodingSize]in H;lia. }
   assert(HIn:inputs_bounded(formation_budget G(Π A B))0 k
     (encodingSize f)(normal_size df)(encodingSize u)(normal_size du)(2*s+C+1)).
   { unfold inputs_bounded,source_input in *;cbn[source_weight]in HI;repeat split;lia. }
   pose proof(HW _ _ _ _ _ _ _ HStage HIn HO HC)as HWorker.
   pose proof(children_three(produce_run G p)(produce_run G q)
     (apply_run(formation_budget G(Π A B))k df f u du))as HChildren.
   rewrite HO.
   assert(HCharge:formation_charge G(Π A B)<=8*s+8).
   { pose proof(formation_charge_bound _ G(Π A B));unfold source_input in HI;
     cbn[source_weight]in HI;cbn[encodingSize]in H;lia. }
   assert(HExtra:fields_volume[encode_nat(formation_budget G(Π A B))]<=4*s+1).
   { pose proof(nat_code_value_bound(formation_budget G(Π A B)));cbn[fields_volume fold_right];lia. }
   eapply Nat.le_trans;[eapply source_frame_linear;eassumption|].
   cbn[production_frames];nia.
 - assert(HP:source_input G p<=s)by(unfold source_input in *;cbn[source_weight]in HI;lia).
   cbn[produce_run]in HO|-*;source_success HO.
   pose proof(IHp G s C R out HP HO HC HW)as HX.
   pose proof(child_resource_bound _ encodeN(produce_run G p))as HChild.
   rewrite HO;eapply Nat.le_trans;[eapply source_frame_linear;try eassumption;
     cbn[fields_volume fold_right];lia|].
   cbn[production_frames children_resource fold_right];nia.
Qed.
Lemma successful_cap_mono stage other s t : stage<=other ->s<=t ->
 successful_cap stage s<=successful_cap other t.
Proof.
 intros HR HS;unfold successful_cap.
 assert(HB:successful_calls stage s<=successful_calls other t).
 { unfold successful_calls;eapply Nat.le_trans with(m:=(S t)^(2*stage+2));
   [apply Nat.pow_le_mono_l;lia|apply Nat.pow_le_mono_r;lia]. }
 apply peak_cap_mono;lia.
Qed.
Lemma successful_cap_input stage s :s<=successful_cap stage s.
Proof.
 unfold successful_cap;pose proof(peak_cap_input(3*successful_calls stage s+5)(s+successful_calls stage s+1));lia.
Qed.

Lemma source_application_cap s C :SourceAppCap s C(successful_cap(2*s)(2*s+C+1)).
Proof.
 intros stage n df f u du out HStage HI HO HC.
 eapply Nat.le_trans.
 - exact(proj1(application_successful_resources stage n df f u du out(2*s+C+1)HO ltac:(lia)HI)).
 - apply successful_cap_mono;lia.
Qed.

Definition source_output_cap s C :=primitive_envelope(successful_cap(2*s)(2*s+C+1)).
Lemma source_polynomial_absorption s C R :s<=R ->C<=R ->2<=R ->
 6*s*(frame_cap s C+R)<=primitive_envelope R.
Proof. intros HS HC HR;unfold frame_cap,primitive_envelope;cbn[Nat.pow];nia. Qed.

Theorem source_output_resources n(G:Ctx nat n)(p:Certificate n)out s C :
 source_input G p<=s ->outcome(produce_run G p)=Some out ->normal_size out<=C ->
 run_resource encodeN(produce_run G p)<=source_output_cap s C /\
 code_size(encode_history(execution(produce_run G p)))<=source_output_cap s C.
Proof.
 intros HI HO HC.
 pose proof(source_input_positive n G p)as HS.
 pose proof(source_successful_resource n p G s C _ out HI HO HC(source_application_cap s C))as HR.
 pose proof(production_frames_weight n p)as HF.
 pose proof(successful_cap_input(2*s)(2*s+C+1))as HX.
 pose proof(encoded_resource_bound _ encodeN(produce_run G p))as HE.
 assert(HF':production_frames p<=s)by(unfold source_input in HI;lia).
 assert(HP:6*s*(frame_cap s C+successful_cap(2*s)(2*s+C+1))<=source_output_cap s C).
 { unfold source_output_cap;apply source_polynomial_absorption;lia. }
 split;nia.
Qed.

Lemma enlarged_successful_cap_elementary stage s :stage<=s ->1<=s ->
 primitive_envelope(successful_cap stage s)<=2^(2^(2^(2*(S s)^2+10))).
Proof.
 intros HR HS;unfold successful_cap;rewrite <-peak_cap_succ.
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

Theorem source_output_cap_elementary s C :
 source_output_cap s C<=2^(2^(2^(2*(2*s+C+2)^2+10))).
Proof.
 unfold source_output_cap;replace(2*s+C+2)with(S(2*s+C+1))by lia.
 apply enlarged_successful_cap_elementary;lia.
Qed.

End PositiveNormalizationSourceOutputResources.
Print Assumptions PositiveNormalizationSourceOutputResources.source_successful_resource.

Print Assumptions PositiveNormalizationSourceOutputResources.source_output_resources.
Print Assumptions PositiveNormalizationSourceOutputResources.source_output_cap_elementary.
