(** Application resource bounds with a single lower-stage substitution bound.
    Neither the numerical envelope nor its input guards inspect worker success. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting PositiveNormalizationExecutionEnvelope
  PositiveNormalizationExecution.
Import ListNotations.

Module PositiveNormalizationExecutionApplicationBound.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
  PositiveNormalizationExecution.PositiveNormalizationExecution.

Lemma local_linear x : 10+4*x<=primitive_envelope x.
Proof. unfold primitive_envelope;cbn[Nat.pow];nia. Qed.
Lemma witness_depth_code w : witness_depth w<=code_size(encodeW w).
Proof. induction w;cbn[witness_depth encodeW code_size];lia. Qed.

Lemma application_precise_base B k s : monotone B ->1<=k ->
 primitive_envelope(primitive_envelope(s+B s))<=application_precise B k s.
Proof.
 intros HB HK;unfold application_precise.
 assert(HS:s<=iterate primitive_envelope(2*k)s)
   by(apply iterate_inflation,local_inflation).
 change(iterate primitive_envelope 2(s+B s)<=
   iterate primitive_envelope(2*k)
     (iterate primitive_envelope(2*k)s+B(iterate primitive_envelope(2*k)s))).
 apply iterate_mono_both;[apply local_mono|apply local_inflation|lia|].
 apply Nat.add_le_mono;[exact HS|now apply HB].
Qed.
Lemma application_precise_step B k j s : monotone B ->k+2<=j ->
 primitive_envelope(primitive_envelope(application_precise B k(primitive_envelope s)))
 <=application_precise B j s.
Proof.
 intros HB HK;unfold application_precise.
 assert(HP:iterate primitive_envelope(2*k)(primitive_envelope s)
   <=iterate primitive_envelope(2*j)s).
 { rewrite iterate_commute.
   change(iterate primitive_envelope(S(2*k))s<=iterate primitive_envelope(2*j)s).
   apply iterate_steps;[apply local_inflation|lia]. }
 change(iterate primitive_envelope(2+2*k)
   (iterate primitive_envelope(2*k)(primitive_envelope s)+
     B(iterate primitive_envelope(2*k)(primitive_envelope s)))
   <=iterate primitive_envelope(2*j)
      (iterate primitive_envelope(2*j)s+B(iterate primitive_envelope(2*j)s))).
 apply iterate_mono_both;[apply local_mono|apply local_inflation|lia|].
 apply Nat.add_le_mono;[exact HP|now apply HB].
Qed.

Lemma app_frame_bound stage n d(f u:Term nat n)du out charge cs extra s L :
 inputs_bounded stage 0 n(encodingSize f)(code_size(encodeN d))
   (encodingSize u)(code_size(encodeN du))s ->
 s<=L ->1<=L ->charge<=L ->output_size encodeN out<=L ->
 fields_volume extra<=L ->children_resource cs<=3*L ->
 run_resource encodeN(app_record stage n d f u du out charge cs extra)
   <=primitive_envelope L.
Proof.
 intros H HS HL HC HO HE HCS;unfold inputs_bounded in H;decompose[and]H.
 unfold app_record,fields,optional;apply frame_resource_bound with(s:=s);
 try assumption;try lia.
 - eapply Nat.le_trans;[apply serialized_term_bound|lia].
 - eapply Nat.le_trans;[apply serialized_term_bound|lia].
Qed.

Lemma singleton_child_resource A(enc:A->code)(r:run A) :
 children_resource[child r]<=run_resource enc r.
Proof. unfold children_resource;cbn[fold_right];pose proof(child_resource_bound A enc r);lia. Qed.
Lemma lambda_output_size da du o :
 output_size encodeN(option_map(fun q=>NExpand(WBeta da du)q)o)
 <=6+code_size(encodeN da)+code_size(encodeN du)+output_size encodeN o.
Proof. destruct o;cbn[option_map output_size encodeN encodeW code_size];lia. Qed.
Lemma expansion_output_size w o :
 output_size encodeN(option_map(fun q=>NExpand(WFunction w)q)o)
 <=5+code_size(encodeW w)+output_size encodeN o.
Proof. destruct o;cbn[option_map output_size encodeN encodeW code_size];lia. Qed.

Theorem application_worker_bound lower stage sb B :
 monotone B ->lower<=stage ->
 (forall m n d t u du s,
   inputs_bounded lower m n(encodingSize t)(code_size(encodeN d))
     (encodingSize u)(code_size(encodeN du))s ->
   run_resource encodeN(sb m n d t u du)<=B s) ->
 forall df n(f u:Term nat n)du s,
 inputs_bounded stage 0 n(encodingSize f)(code_size(encodeN df))
   (encodingSize u)(code_size(encodeN du))s ->
 run_resource encodeN(@app_run_with stage sb df n f u du)
   <=application_precise B(code_size(encodeN df))s.
Proof.
 intros HB HLS HSB df;induction df as[a|da IHA db IHB|w q IH];intros n f u du s H.
 - pose proof H as HI;unfold inputs_bounded in HI;decompose[and]HI.
   pose proof(local_linear(s+B s))as HL.
   cbn[app_run_with].
   eapply Nat.le_trans with(m:=primitive_envelope(primitive_envelope(s+B s))).
   + eapply app_frame_bound with(s:=s);try exact H;try lia.
     * cbn[output_size encodeN encodeA code_size].
       cbn[encodeN code_size]in *;lia.
     * unfold fields_volume;cbn;lia.
     * unfold children_resource;cbn;lia.
   + apply application_precise_base;[exact HB|cbn[encodeN code_size];lia].
 - pose proof H as HI;unfold inputs_bounded in HI;decompose[and]HI.
   pose proof(local_linear(s+B s))as HL.
   cbn[encodeN code_size]in HI.
   destruct f;cbn[app_run_with];
   eapply Nat.le_trans with(m:=primitive_envelope(primitive_envelope(s+B s))).
   2,4,6,8,10:apply application_precise_base;[exact HB|cbn[encodeN code_size];lia].
   all:try(eapply app_frame_bound with(s:=s);try exact H;try lia;
     [cbn[output_size];lia|unfold fields_volume;cbn;lia|unfold children_resource;cbn;lia]).
   assert(HQ:run_resource encodeN(sb 0 n db f2 u du)<=B s).
   { apply HSB;unfold inputs_bounded;cbn[encodingSize encodeN code_size]in *;repeat split;try lia.
     change(@encodingSize(S n)f2<=s);lia. }
   eapply app_frame_bound with(s:=s);try exact H;try lia.
   + pose proof(lambda_output_size da du(outcome(sb 0 n db f2 u du))).
     pose proof(output_resource_bound _ encodeN(sb 0 n db f2 u du)).
     cbn[encodeN code_size]in *;lia.
   + unfold fields_volume;cbn;lia.
   + pose proof(singleton_child_resource _ encodeN(sb 0 n db f2 u du));lia.
 - pose proof H as HI;unfold inputs_bounded in HI;decompose[and]HI.
   assert(HW:witness_depth w<=s).
   { pose proof(witness_depth_code w);cbn[encodeN code_size]in *;lia. }
   pose proof(target_charge_uniform w n f s HW ltac:(lia))as HC.
   pose proof(witness_target_costed_correct w n f)as HT.
   cbn[app_run_with].
   destruct(witness_target_costed f w)as[g c]eqn:E;cbn[fst snd]in HC,HT;symmetry in HT.
   destruct g as[g|].
   + assert(HG:encodingSize g<=primitive_envelope s).
     { pose proof(witness_target_encoding w n f g HT)as HGE.
       eapply Nat.le_trans;[exact HGE|].
       eapply Nat.le_trans with(m:=s^3);[apply Nat.pow_le_mono_l;lia|].
       unfold primitive_envelope;cbn[Nat.pow];nia. }
     assert(HI':inputs_bounded stage 0 n(encodingSize g)(code_size(encodeN q))
       (encodingSize u)(code_size(encodeN du))(primitive_envelope s)).
     { pose proof(local_inflation s);unfold inputs_bounded;
       cbn[encodeN code_size]in *;repeat split;lia. }
     specialize(IH n g u du(primitive_envelope s)HI').
     set(R:=application_precise B(code_size(encodeN q))(primitive_envelope s))in *.
     assert(HR:primitive_envelope s<=R)by(apply application_precise_inflation).
     pose proof(local_linear R)as HL.
     pose proof(local_inflation s)as HSI.
     eapply Nat.le_trans with(m:=primitive_envelope(primitive_envelope R)).
     * eapply app_frame_bound with(s:=s);try exact H;try lia.
       -- pose proof(expansion_output_size w(outcome(@app_run_with stage sb q n g u du))).
          pose proof(output_resource_bound _ encodeN(@app_run_with stage sb q n g u du)).
          cbn[encodeN code_size]in *;pose proof(local_inflation s);lia.
       -- unfold fields_volume;cbn[fold_right optional code_size].
          pose proof(serialized_target_uniform w n f g s HT ltac:(lia));lia.
       -- pose proof(singleton_child_resource _ encodeN(@app_run_with stage sb q n g u du));lia.
     * unfold R;apply application_precise_step;[exact HB|cbn[encodeN code_size];lia].
   + pose proof(local_linear(s+B s))as HL.
     assert(HP:primitive_envelope s<=primitive_envelope(s+B s))
       by(apply local_mono;lia).
     eapply Nat.le_trans with(m:=primitive_envelope(primitive_envelope(s+B s))).
     * eapply app_frame_bound with(s:=s);try exact H;try lia.
       -- cbn[output_size];lia.
       -- unfold fields_volume;cbn[fold_right optional code_size];lia.
       -- unfold children_resource;cbn;lia.
     * apply application_precise_base;[exact HB|cbn[encodeN code_size];lia].
Qed.

Corollary application_worker_budget lower stage sb B :
 monotone B ->lower<=stage ->
 (forall m n d t u du s,
   inputs_bounded lower m n(encodingSize t)(code_size(encodeN d))
     (encodingSize u)(code_size(encodeN du))s ->
   run_resource encodeN(sb m n d t u du)<=B s) ->
 forall df n(f u:Term nat n)du s,
 inputs_bounded stage 0 n(encodingSize f)(code_size(encodeN df))
   (encodingSize u)(code_size(encodeN du))s ->
 run_resource encodeN(@app_run_with stage sb df n f u du)<=application_budget B s.
Proof.
 intros HB HL HS df n f u du s H;eapply Nat.le_trans.
 - exact(application_worker_bound lower stage sb B HB HL HS df n f u du s H).
 - unfold application_budget;apply application_precise_mono;try exact HB;try lia.
   unfold inputs_bounded in H;tauto.
Qed.

End PositiveNormalizationExecutionApplicationBound.
Print Assumptions PositiveNormalizationExecutionApplicationBound.application_precise_step.
Print Assumptions PositiveNormalizationExecutionApplicationBound.application_worker_bound.
Print Assumptions PositiveNormalizationExecutionApplicationBound.application_worker_budget.
