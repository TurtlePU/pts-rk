(** Joint peak-data and declared primitive-work bounds for the literal
    stage-one substitution and stage-two application workers. The depth
    cap follows the input certificate, not accumulated child resources.
    Raw failures, eager siblings, annotations and arbitrary cutoffs remain.
    These are external recorded-data/declared-charge bounds, not native
    auxiliary-witness, serialization-time or bit-runtime bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
 PositiveNormalizationCertificates PositiveNormalizationSerialization
 PositiveNormalizationStratified PositiveNormalizationSubstitutionBounds
 PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecutionEnvelope PositiveNormalizationExecutionSubstitutionBound
 PositiveNormalizationCallBounds PositiveNormalizationTraceBounds
 PositiveNormalizationPeakEnvelope PositiveNormalizationFrameBounds
 PositiveNormalizationSubstitutionOutput PositiveNormalizationApplicationOutput
 PositiveNormalizationBaseResources.
Import ListNotations.

Module PositiveNormalizationNextResources.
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
 PositiveNormalizationCallBounds.PositiveNormalizationCallBounds
 PositiveNormalizationTraceBounds.PositiveNormalizationTraceBounds
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope
 PositiveNormalizationFrameBounds.PositiveNormalizationFrameBounds
 PositiveNormalizationSubstitutionOutput.PositiveNormalizationSubstitutionOutput
 PositiveNormalizationApplicationOutput.PositiveNormalizationApplicationOutput
 PositiveNormalizationBaseResources.PositiveNormalizationBaseResources.


Definition next_certificate_cap s := (4*s)^s.
Definition next_peak k s c := peak_cap(2*next_certificate_cap s+2*k+3)c.

Lemma next_certificate_bound s a b : 1<=s -> a<=s -> b<=s ->
 (4*b)^a<=next_certificate_cap s.
Proof.
 intros HS HA HB;unfold next_certificate_cap.
 eapply Nat.le_trans with(m:=(4*s)^a);[apply Nat.pow_le_mono_l;lia|].
 apply Nat.pow_le_mono_r;lia.
Qed.

Lemma next_certificate_large s : 1<=s -> 4*s<=next_certificate_cap s.
Proof.
 intro HS;unfold next_certificate_cap.
 rewrite <-(Nat.pow_1_r(4*s)) at 1;apply Nat.pow_le_mono_r;lia.
Qed.

Lemma next_peak_local k s c :
 primitive_envelope(primitive_envelope c)<=next_peak k s c.
Proof.
 change(peak_cap 2 c<=peak_cap(2*next_certificate_cap s+2*k+3)c).
 apply peak_cap_depth_mono;lia.
Qed.
Lemma next_peak_child A (r:run A) j k s c : j<k ->
 PeakWork(next_peak j s(primitive_envelope c))r -> PeakWork(next_peak k s c)r.
Proof.
 intros HJ HR;eapply peak_work_mono;[|exact HR].
 unfold next_peak;rewrite peak_cap_shift;apply peak_cap_depth_mono;lia.
Qed.
Lemma next_peak_callback A (r:run A) j k s c : j<=next_certificate_cap s ->
 PeakWork(base_peak j(primitive_envelope c))r -> PeakWork(next_peak k s c)r.
Proof.
 intros HJ HR;eapply peak_work_mono;[|exact HR].
 unfold base_peak,next_peak;rewrite peak_cap_shift;apply peak_cap_depth_mono;lia.
Qed.

Theorem one_run_outputs :
 (forall d m n t u du s, 1<=s -> normal_size d<=s -> normal_size du<=s ->
   output_size encodeN(outcome(@subN_run_with 1(apply_run 1)d m n t u du))<=next_certificate_cap s+4) /\
 (forall d m n t u du s, 1<=s -> atomic_size d<=s -> normal_size du<=s ->
   output_size encode_atomic(outcome(@subA_run_with 1(apply_run 1)d m n t u du))<=next_certificate_cap s+4) /\
 (forall d m n t u du s, 1<=s -> step_size d<=s -> normal_size du<=s ->
   output_size encodeW(outcome(@subW_run_with 1(apply_run 1)d m n t u du))<=next_certificate_cap s+4).
Proof.
 destruct(sub_runs_erasure 1(apply_run 1)(apply_at 1)(apply_run_erasure 1))as[EN[EA EW]].
 split;[|split];intros d m n t u du s HS HD HU.
 - rewrite EN;pose proof(proj1 substitution_one_result_bounds d m n t u du)as H.
   change(substitute_at 1 m n d t u du)with(subN_with(apply_at 1)d t u du)in H.
   pose proof(next_certificate_bound s (normal_size d)(normal_size du)HS HD HU)as HQ.
   destruct(subN_with(apply_at 1)d t u du)as[q|];unfold normal_size in *;
     cbn[result_size output_size]in *;lia.
 - rewrite EA;pose proof(proj1(proj2 substitution_one_result_bounds)d m n t u du)as H.
   pose proof(next_certificate_bound s (atomic_size d)(normal_size du)HS HD HU)as HQ.
   destruct(subA_with(apply_at 1)d t u du)as[[a|q]|];
     cbn[result_size atomic_result_size output_size encode_atomic code_size]in *;
     unfold normal_size,atomic_size in *;lia.
 - rewrite EW;pose proof(proj2(proj2 substitution_one_result_bounds)d m n t u du)as H.
   pose proof(next_certificate_bound s (step_size d)(normal_size du)HS HD HU)as HQ.
   destruct(subW_with(apply_at 1)d t u du)as[q|];unfold normal_size,step_size in *;
     cbn[result_size output_size]in *;lia.
Qed.

Theorem two_run_output n df(f u:Term nat n)du s :
 1<=s -> normal_size df<=s -> normal_size du<=s ->
 output_size encodeN(outcome(apply_run 2 n df f u du))<=next_certificate_cap s+4.
Proof.
 intros HS HD HU;rewrite apply_run_erasure.
 pose proof(application_two_result_bound n df f u du)as H.
 pose proof(next_certificate_bound s (normal_size df)(normal_size du)HS HD HU)as HQ.
 destruct(apply_at 2 n df f u du)as[q|];unfold normal_size in *;
   cbn[result_size output_size]in *;lia.
Qed.

Ltac next_setup K :=
 lazymatch goal with H:inputs_bounded _ _ _ _ _ _ _ ?c,
 HS:1<= ?s, HQ:next_certificate_cap ?s<= ?c|-_=>
 pose proof H as HI;unfold inputs_bounded in HI;
 destruct HI as[Hpos[Hstage[Hm[Hn[Ht[Hd[Hu Hdu]]]]]]];
 let C:=fresh "C"in set(C:=next_peak K s c);
 assert(HPP:primitive_envelope(primitive_envelope c)<=C)by(unfold C;apply next_peak_local);
 pose proof(primitive_envelope_inflation c)as HP;
 pose proof(primitive_envelope_inflation(primitive_envelope c))as HPPinfl;
 pose proof(local_linear c)as HInputLinear;
 pose proof(local_linear(primitive_envelope c))as HLinear
 end.

Ltac next_child IH r child_size :=
 lazymatch goal with C:=next_peak ?K ?s ?c|-_=>
 let HR:=fresh "HR"in
 assert(HR:PeakWork C r)by
 (unfold C;eapply next_peak_child with(j:=child_size);
 [unfold normal_size,atomic_size,step_size in *;cbn[encodeN encodeA encodeW code_size]in *;lia|
  apply IH;try assumption;
  unfold inputs_bounded;
  unfold normal_size,atomic_size,step_size in *;
  cbn[encodingSize encodeN encodeA encodeW code_size]in *;
  repeat split;try lia;
  try match goal with |- @encodingSize _ ?term <= ?limit =>
    let T:=type of term in lazymatch T with Term nat ?scope=>
      change(@encodingSize scope term<=limit);lia end
  end])
 end.

Ltac next_children := repeat first[apply child_peak_work;assumption|constructor].
Ltac next_output bound :=
 let HQO:=fresh "HQO"in pose proof bound as HQO;
 lazymatch type of HQO with output_size ?enc ?out<=_=>
 lazymatch goal with H:inputs_bounded _ _ _ _ _ _ _ ?c|-_=>
 assert(HO:output_size enc out<=4*c*c+4)by nia end end.
Ltac next_finish :=
 lazymatch goal with H:inputs_bounded _ _ _ _ _ _ _ ?c,
 HO:output_size _ _<=4*?c*?c+4, HPP:primitive_envelope(primitive_envelope ?c)<=_ |- _=>
 unfold normal_record,atomic_record,step_record,app_record;
 eapply record_peak_work with(s:=c);
 [exact H|exact HO|
  cbn[fields_volume fold_right];unfold optional;rewrite ?output_encoding_size;
  cbn[code_size output_size]in *;lia|
  exact HPP|lia|next_children]
 end.
Theorem substitution_one_peak_work :
 (forall d m n t u du s c,
   1<=s -> normal_size du<=s -> normal_size d<=s -> next_certificate_cap s<=c ->
   inputs_bounded 1 m n(encodingSize t)(normal_size d)(encodingSize u)(normal_size du)c ->
   PeakWork(next_peak(normal_size d)s c)(substitute_run 1 m n d t u du)) /\
 (forall d m n t u du s c,
   1<=s -> normal_size du<=s -> atomic_size d<=s -> next_certificate_cap s<=c ->
   inputs_bounded 1 m n(encodingSize t)(atomic_size d)(encodingSize u)(normal_size du)c ->
   PeakWork(next_peak(atomic_size d)s c)(@subA_run_with 1(apply_run 1) d m n t u du)) /\
 (forall d m n t u du s c,
   1<=s -> normal_size du<=s -> step_size d<=s -> next_certificate_cap s<=c ->
   inputs_bounded 1 m n(encodingSize t)(step_size d)(encodingSize u)(normal_size du)c ->
   PeakWork(next_peak(step_size d)s c)(@subW_run_with 1(apply_run 1) d m n t u du)).
Proof.
 change(substitute_run 1)with(sub_run 1(apply_run 1));unfold sub_run.
 apply certificates_induction.
 - intros a IH m n t u du s c HS HUOriginal HDOriginal HQ H;next_setup(normal_size(NAtomic a)).
   next_output (proj1 one_run_outputs (NAtomic a)m n t u du s HS HDOriginal HUOriginal).
   cbn[subN_run_with]in HO|-*.
   next_child IH (@subA_run_with 1(apply_run 1) a m n t u du)(atomic_size a).
   next_finish.
 - intros da IHA db IHB m n t u du s c HS HUOriginal HDOriginal HQ H;next_setup(normal_size(NLambda da db)).
   next_output (proj1 one_run_outputs (NLambda da db)m n t u du s HS HDOriginal HUOriginal).
   destruct t;cbn[subN_run_with]in HO|-*;try solve[next_finish].
   next_child IHA (@subN_run_with 1(apply_run 1) da m n t1 u du)(normal_size da).
   next_child IHB (@subN_run_with 1(apply_run 1) db (S m)n t2 u du)(normal_size db).
   next_finish.
 - intros w qW q IHQ m n t u du s c HS HUOriginal HDOriginal HQ H;next_setup(normal_size(NExpand w q)).
   next_output (proj1 one_run_outputs (NExpand w q)m n t u du s HS HDOriginal HUOriginal).
   pose proof(target_data w _ t c ltac:(unfold normal_size in Hd;cbn[encodeN code_size]in Hd;lia)Ht)
     as[HC[HE HT]].
   cbn[subN_run_with]in HO|-*.
   destruct(witness_target_costed t w)as[v charge]eqn:ET;
     cbn[fst snd]in HC,HE,HT;destruct v as[v|];[|next_finish].
   assert(HV:encodingSize v<=primitive_envelope c)by(apply HT;reflexivity).
   next_child qW (@subW_run_with 1(apply_run 1) w m n t u du)(step_size w).
   next_child IHQ (@subN_run_with 1(apply_run 1) q m n v u du)(normal_size q).
   next_finish.
 - intros m n t u du s c HS HUOriginal HDOriginal HQ H;next_setup(atomic_size ASort).
   next_output (proj1(proj2 one_run_outputs) ASort m n t u du s HS HDOriginal HUOriginal).
   destruct t;cbn[subA_run_with]in HO|-*;next_finish.
 - intros m n t u du s c HS HUOriginal HDOriginal HQ H;next_setup(atomic_size AVar).
   next_output (proj1(proj2 one_run_outputs) AVar m n t u du s HS HDOriginal HUOriginal).
   destruct t;cbn[subA_run_with]in HO|-*;next_finish.
 - intros da IHA db IHB m n t u du s c HS HUOriginal HDOriginal HQ H;next_setup(atomic_size(AProduct da db)).
   next_output (proj1(proj2 one_run_outputs) (AProduct da db)m n t u du s HS HDOriginal HUOriginal).
   destruct t;cbn[subA_run_with]in HO|-*;try solve[next_finish].
   next_child IHA (@subN_run_with 1(apply_run 1) da m n t1 u du)(normal_size da).
   next_child IHB (@subN_run_with 1(apply_run 1) db (S m)n t2 u du)(normal_size db).
   next_finish.
 - intros df IHF dx IHX m n t u du s c HS HUOriginal HDOriginal HQ H;next_setup(atomic_size(AApplication df dx)).
   next_output (proj1(proj2 one_run_outputs) (AApplication df dx)m n t u du s HS HDOriginal HUOriginal).
   destruct t;cbn[subA_run_with]in HO|-*;try solve[next_finish].
   next_child IHF (@subA_run_with 1(apply_run 1) df m n t1 u du)(atomic_size df).
   next_child IHX (@subN_run_with 1(apply_run 1) dx m n t2 u du)(normal_size dx).
   destruct(outcome(subA_run_with 1(apply_run 1) df t1 u du))as[[a|q]|]eqn:EH;
   destruct(outcome(subN_run_with 1(apply_run 1) dx t2 u du))as[qx|]eqn:EX;
     try solve[next_finish].
   assert(HDF:atomic_size df<=s)by(unfold atomic_size in *;cbn[encodeA code_size]in *;lia).
   assert(HDX:normal_size dx<=s)by(unfold atomic_size,normal_size in *;cbn[encodeA code_size]in *;lia).
   assert(HFOut:normal_size q<=next_certificate_cap s).
   { eapply Nat.le_trans;[eapply stage_one_returned_head;exact EH|].
     now apply next_certificate_bound. }
   assert(HXOut:normal_size qx<=next_certificate_cap s).
   { rewrite(proj1(sub_runs_erasure 1(apply_run 1)(apply_at 1)(apply_run_erasure 1))dx m n t2 u du)in EX.
     eapply Nat.le_trans;[exact(proj1 substitution_one_certificate_bounds dx m n t2 u du qx EX)|].
     now apply next_certificate_bound. }
   pose proof(subst_data m n t1 u c Hm ltac:(cbn[encodingSize]in Ht;lia)Hu)as[HF CF].
   pose proof(subst_data m n t2 u c Hm ltac:(cbn[encodingSize]in Ht;lia)Hu)as[HX CX].
   destruct(subst_at_costed m n t1 u)as[f' cf]eqn:EF;
   destruct(subst_at_costed m n t2 u)as[x' cx]eqn:EX';cbn[fst snd]in HF,CF,HX,CX.
   assert(HCallback:PeakWork C(apply_run 1(m+n)q f' x' qx)).
   { unfold C;eapply next_peak_callback;[exact HFOut|].
     apply application_one_peak_work;unfold inputs_bounded;repeat split;try lia. }
   next_finish.
 - intros da IHA dx IHX m n t u du s c HS HUOriginal HDOriginal HQ H;next_setup(step_size(WBeta da dx)).
   next_output (proj2(proj2 one_run_outputs) (WBeta da dx)m n t u du s HS HDOriginal HUOriginal).
   destruct t;cbn[subW_run_with]in HO|-*;try solve[next_finish].
   destruct t1;try solve[next_finish].
   next_child IHA (@subN_run_with 1(apply_run 1) da m n t1_1 u du)(normal_size da).
   next_child IHX (@subN_run_with 1(apply_run 1) dx m n t2 u du)(normal_size dx).
   next_finish.
 - intros w IH m n t u du s c HS HUOriginal HDOriginal HQ H;next_setup(step_size(WFunction w)).
   next_output (proj2(proj2 one_run_outputs) (WFunction w)m n t u du s HS HDOriginal HUOriginal).
   destruct t;cbn[subW_run_with]in HO|-*;try solve[next_finish].
   next_child IH (@subW_run_with 1(apply_run 1) w m n t1 u du)(step_size w).
   next_finish.
Qed.

Theorem application_two_peak_work df : forall n (f u:Term nat n) du s c,
 1<=s -> normal_size du<=s -> normal_size df<=s -> next_certificate_cap s<=c ->
 inputs_bounded 2 0 n(encodingSize f)(normal_size df)(encodingSize u)(normal_size du)c ->
 PeakWork(next_peak(normal_size df)s c)(apply_run 2 n df f u du).
Proof.
 change(forall n (f u:Term nat n) du s c,
 1<=s -> normal_size du<=s -> normal_size df<=s -> next_certificate_cap s<=c ->
 inputs_bounded 2 0 n(encodingSize f)(normal_size df)(encodingSize u)(normal_size du)c ->
 PeakWork(next_peak(normal_size df)s c)(app_run_with 2(substitute_run 1)df f u du)).
 induction df as[a|da IHA db IHB|w q IH];intros n f u du s c HS HUOriginal HDOriginal HQ H.
 - next_setup(normal_size(NAtomic a)).
   next_output (two_run_output n(NAtomic a)f u du s HS HDOriginal HUOriginal).
   change(output_size encodeN(outcome(app_run_with 2(substitute_run 1)(NAtomic a)f u du))<=4*c*c+4)in HO.
   cbn[app_run_with]in HO|-*;next_finish.
 - next_setup(normal_size(NLambda da db)).
   next_output (two_run_output n(NLambda da db)f u du s HS HDOriginal HUOriginal).
   change(output_size encodeN(outcome(app_run_with 2(substitute_run 1)(NLambda da db)f u du))<=4*c*c+4)in HO.
   destruct f;cbn[app_run_with]in HO|-*;try solve[next_finish].
   pose proof(proj1 substitution_one_peak_work db)as IHSub.
   next_child IHSub (substitute_run 1 0 n db f2 u du)(normal_size db).
   next_finish.
 - next_setup(normal_size(NExpand w q)).
   next_output (two_run_output n(NExpand w q)f u du s HS HDOriginal HUOriginal).
   change(output_size encodeN(outcome(app_run_with 2(substitute_run 1)(NExpand w q)f u du))<=4*c*c+4)in HO.
   pose proof(target_data w _ f c ltac:(unfold normal_size in Hd;cbn[encodeN code_size]in Hd;lia)Ht)
     as[HC[HE HT]].
   cbn[app_run_with]in HO|-*.
   destruct(witness_target_costed f w)as[g charge]eqn:ET;
     cbn[fst snd]in HC,HE,HT;destruct g as[g|];[|next_finish].
   assert(HG:encodingSize g<=primitive_envelope c)by(apply HT;reflexivity).
   next_child IH (@app_run_with 2(substitute_run 1)q n g u du)(normal_size q).
   next_finish.
Qed.


End PositiveNormalizationNextResources.
Print Assumptions PositiveNormalizationNextResources.substitution_one_peak_work.
Print Assumptions PositiveNormalizationNextResources.application_two_peak_work.
