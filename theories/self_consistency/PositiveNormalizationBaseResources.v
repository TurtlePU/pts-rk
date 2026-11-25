(** Joint peak-data and declared primitive-work bounds for the literal
    stage-zero substitution and stage-one application workers. The depth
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
 PositiveNormalizationPeakEnvelope PositiveNormalizationFrameBounds.
Import ListNotations.

Module PositiveNormalizationBaseResources.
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
 PositiveNormalizationFrameBounds.PositiveNormalizationFrameBounds.

Definition base_peak k s := peak_cap(S(2*k))s.
Lemma base_peak_local k s : 1<=k ->
 primitive_envelope(primitive_envelope s)<=base_peak k s.
Proof. apply peak_cap_two_local. Qed.
Lemma base_peak_three k s : 1<=k ->
 primitive_envelope(primitive_envelope(primitive_envelope s))<=base_peak k s.
Proof.
 intro H;change(peak_cap 3 s<=peak_cap(S(2*k))s).
 apply peak_cap_depth_mono;lia.
Qed.
Lemma base_peak_child A (r:run A) j k s : j<k ->
 PeakWork(base_peak j(primitive_envelope s))r -> PeakWork(base_peak k s)r.
Proof.
 intros HJ HR;eapply peak_work_mono;[apply peak_cap_child;exact HJ|exact HR].
Qed.

Ltac base_setup K :=
 lazymatch goal with H:inputs_bounded _ _ _ _ _ _ _ ?s|-_=>
 pose proof H as HI;unfold inputs_bounded in HI;
 destruct HI as[Hpos[Hstage[Hm[Hn[Ht[Hd[Hu Hdu]]]]]]];
 let C:=fresh "C" in set(C:=base_peak K s);
 assert(HK:1<=K)by apply code_size_positive;
 assert(HPP:primitive_envelope(primitive_envelope s)<=C)by(unfold C;now apply base_peak_local);
 assert(HPPP:primitive_envelope(primitive_envelope(primitive_envelope s))<=C)
   by(unfold C;now apply base_peak_three);
 pose proof(primitive_envelope_inflation s)as HP;
 pose proof(primitive_envelope_inflation(primitive_envelope s))as HPPinfl;
 pose proof(local_linear s)as HInputLinear;
 pose proof(local_linear(primitive_envelope s))as HLinear
 end.

Ltac base_child IH r child_size :=
 lazymatch goal with C:=base_peak ?K ?s|-_=>
 let HR:=fresh "HR"in
 assert(HR:PeakWork C r)by
 (unfold C;eapply base_peak_child with(j:=child_size);
 [unfold normal_size,atomic_size,step_size in *;cbn[encodeN encodeA encodeW code_size]in *;lia|
  apply IH;unfold inputs_bounded;
  unfold normal_size,atomic_size,step_size in *;
  cbn[encodingSize encodeN encodeA encodeW code_size]in *;
  repeat split;try lia;
  try match goal with |- @encodingSize _ ?term <= ?limit =>
    let T:=type of term in lazymatch T with Term nat ?scope=>
      change(@encodingSize scope term<=limit);lia end
  end])
 end.

Ltac base_children := repeat first[apply child_peak_work;assumption|constructor].
Ltac base_finish :=
 lazymatch goal with H:inputs_bounded _ _ _ _ _ _ _ ?s,
 HO:output_size _ _<=4*?s*?s+4, HPP:primitive_envelope(primitive_envelope ?s)<=_ |- _=>
 unfold normal_record,atomic_record,step_record,app_record;
 eapply record_peak_work with(s:=s);
 [exact H|exact HO|
  cbn[fields_volume fold_right];unfold optional;rewrite ?output_encoding_size;
  cbn[code_size output_size]in *;lia|
  exact HPP|lia|base_children]
 end.

Theorem substitution_zero_peak_work :
 (forall d m n t u du s,
   inputs_bounded 0 m n(encodingSize t)(normal_size d)(encodingSize u)(normal_size du)s ->
   PeakWork(base_peak(normal_size d)s)(substitute_run 0 m n d t u du)) /\
 (forall d m n t u du s,
   inputs_bounded 0 m n(encodingSize t)(atomic_size d)(encodingSize u)(normal_size du)s ->
   PeakWork(base_peak(atomic_size d)s)(@subA_run_with 0 reject_run d m n t u du)) /\
 (forall d m n t u du s,
   inputs_bounded 0 m n(encodingSize t)(step_size d)(encodingSize u)(normal_size du)s ->
   PeakWork(base_peak(step_size d)s)(@subW_run_with 0 reject_run d m n t u du)).
Proof.
 change(substitute_run 0)with(sub_run 0 reject_run);unfold sub_run.
 apply certificates_induction.
 - intros a IH m n t u du s H;base_setup(normal_size(NAtomic a)).
   pose proof(proj1 zero_run_outputs (NAtomic a)m n t u du s Hd Hdu)as HO.
   cbn[subN_run_with]in HO|-*.
   base_child IH (@subA_run_with 0 reject_run a m n t u du)(atomic_size a).
   base_finish.
 - intros da IHA db IHB m n t u du s H;base_setup(normal_size(NLambda da db)).
   pose proof(proj1 zero_run_outputs (NLambda da db)m n t u du s Hd Hdu)as HO.
   destruct t;cbn[subN_run_with]in HO|-*;try solve[base_finish].
   base_child IHA (@subN_run_with 0 reject_run da m n t1 u du)(normal_size da).
   base_child IHB (@subN_run_with 0 reject_run db (S m)n t2 u du)(normal_size db).
   base_finish.
 - intros w qW q IHQ m n t u du s H;base_setup(normal_size(NExpand w q)).
   pose proof(proj1 zero_run_outputs (NExpand w q)m n t u du s Hd Hdu)as HO.
   pose proof(target_data w _ t s ltac:(unfold normal_size in Hd;cbn[encodeN code_size]in Hd;lia)Ht)
     as[HC[HE HT]].
   cbn[subN_run_with]in HO|-*.
   destruct(witness_target_costed t w)as[v charge]eqn:ET;
     cbn[fst snd]in HC,HE,HT;destruct v as[v|];[|base_finish].
   assert(HV:encodingSize v<=primitive_envelope s)by(apply HT;reflexivity).
   base_child qW (@subW_run_with 0 reject_run w m n t u du)(step_size w).
   base_child IHQ (@subN_run_with 0 reject_run q m n v u du)(normal_size q).
   base_finish.
 - intros m n t u du s H;base_setup(atomic_size ASort).
   pose proof(proj1(proj2 zero_run_outputs) ASort m n t u du s Hd Hdu)as HO.
   destruct t;cbn[subA_run_with]in HO|-*;base_finish.
 - intros m n t u du s H;base_setup(atomic_size AVar).
   pose proof(proj1(proj2 zero_run_outputs) AVar m n t u du s Hd Hdu)as HO.
   destruct t;cbn[subA_run_with]in HO|-*;base_finish.
 - intros da IHA db IHB m n t u du s H;base_setup(atomic_size(AProduct da db)).
   pose proof(proj1(proj2 zero_run_outputs) (AProduct da db)m n t u du s Hd Hdu)as HO.
   destruct t;cbn[subA_run_with]in HO|-*;try solve[base_finish].
   base_child IHA (@subN_run_with 0 reject_run da m n t1 u du)(normal_size da).
   base_child IHB (@subN_run_with 0 reject_run db (S m)n t2 u du)(normal_size db).
   base_finish.
 - intros df IHF dx IHX m n t u du s H;base_setup(atomic_size(AApplication df dx)).
   pose proof(proj1(proj2 zero_run_outputs) (AApplication df dx)m n t u du s Hd Hdu)as HO.
   destruct t;cbn[subA_run_with]in HO|-*;try solve[base_finish].
   base_child IHF (@subA_run_with 0 reject_run df m n t1 u du)(atomic_size df).
   base_child IHX (@subN_run_with 0 reject_run dx m n t2 u du)(normal_size dx).
   destruct(outcome(subA_run_with 0 reject_run df t1 u du))as[[a|q]|]eqn:EH;
   destruct(outcome(subN_run_with 0 reject_run dx t2 u du))as[qx|]eqn:EX;
     try solve[base_finish].
   pose proof(proj1(proj2 zero_run_outputs) df m n t1 u du s
     ltac:(unfold atomic_size,normal_size in *;cbn[encodeA code_size]in Hd;lia)Hdu)as HFOut.
   pose proof(proj1 zero_run_outputs dx m n t2 u du s
     ltac:(unfold atomic_size,normal_size in *;cbn[encodeA code_size]in Hd;lia)Hdu)as HXOut.
   rewrite EH in HFOut;rewrite EX in HXOut.
   cbn[output_size encode_atomic code_size]in HFOut,HXOut.
   pose proof(subst_data m n t1 u s Hm ltac:(cbn[encodingSize]in Ht;lia)Hu)as[HF CF].
   pose proof(subst_data m n t2 u s Hm ltac:(cbn[encodingSize]in Ht;lia)Hu)as[HX CX].
   destruct(subst_at_costed m n t1 u)as[f' cf]eqn:EF;
   destruct(subst_at_costed m n t2 u)as[x' cx]eqn:EX';cbn[fst snd]in HF,CF,HX,CX.
   assert(HPolynomial:4*s*s+4<=primitive_envelope s).
   { unfold primitive_envelope;cbn[Nat.pow];nia. }
   assert(HCallback:PeakWork C(reject_run(m+n)q f' x' qx)).
   { unfold reject_run,app_record;eapply record_peak_work with(s:=primitive_envelope s).
     - unfold inputs_bounded;repeat split;try lia.
     - cbn[output_size];lia.
     - cbn[fields_volume fold_right];lia.
     - exact HPPP.
     - lia.
     - constructor. }
   base_finish.
 - intros da IHA dx IHX m n t u du s H;base_setup(step_size(WBeta da dx)).
   pose proof(proj2(proj2 zero_run_outputs) (WBeta da dx)m n t u du s Hd Hdu)as HO.
   destruct t;cbn[subW_run_with]in HO|-*;try solve[base_finish].
   destruct t1;try solve[base_finish].
   base_child IHA (@subN_run_with 0 reject_run da m n t1_1 u du)(normal_size da).
   base_child IHX (@subN_run_with 0 reject_run dx m n t2 u du)(normal_size dx).
   base_finish.
 - intros w IH m n t u du s H;base_setup(step_size(WFunction w)).
   pose proof(proj2(proj2 zero_run_outputs) (WFunction w)m n t u du s Hd Hdu)as HO.
   destruct t;cbn[subW_run_with]in HO|-*;try solve[base_finish].
   base_child IH (@subW_run_with 0 reject_run w m n t1 u du)(step_size w).
   base_finish.
Qed.

Theorem application_one_peak_work df : forall n (f u:Term nat n) du s,
 inputs_bounded 1 0 n(encodingSize f)(normal_size df)(encodingSize u)(normal_size du)s ->
 PeakWork(base_peak(normal_size df)s)(apply_run 1 n df f u du).
Proof.
 change(forall n (f u:Term nat n) du s,
 inputs_bounded 1 0 n(encodingSize f)(normal_size df)(encodingSize u)(normal_size du)s ->
 PeakWork(base_peak(normal_size df)s)(app_run_with 1(substitute_run 0)df f u du)).
 induction df as[a|da IHA db IHB|w q IH];intros n f u du s H.
 - base_setup(normal_size(NAtomic a)).
   pose proof(one_run_output n(NAtomic a)f u du s Hd Hdu)as HO.
   change(output_size encodeN(outcome(app_run_with 1(substitute_run 0)(NAtomic a)f u du))<=4*s*s+4)in HO.
   cbn[app_run_with]in HO|-*;base_finish.
 - base_setup(normal_size(NLambda da db)).
   pose proof(one_run_output n(NLambda da db)f u du s Hd Hdu)as HO.
   change(output_size encodeN(outcome(app_run_with 1(substitute_run 0)(NLambda da db)f u du))<=4*s*s+4)in HO.
   destruct f;cbn[app_run_with]in HO|-*;try solve[base_finish].
   pose proof(proj1 substitution_zero_peak_work db)as IHSub.
   base_child IHSub (substitute_run 0 0 n db f2 u du)(normal_size db).
   base_finish.
 - base_setup(normal_size(NExpand w q)).
   pose proof(one_run_output n(NExpand w q)f u du s Hd Hdu)as HO.
   change(output_size encodeN(outcome(app_run_with 1(substitute_run 0)(NExpand w q)f u du))<=4*s*s+4)in HO.
   pose proof(target_data w _ f s ltac:(unfold normal_size in Hd;cbn[encodeN code_size]in Hd;lia)Ht)
     as[HC[HE HT]].
   cbn[app_run_with]in HO|-*.
   destruct(witness_target_costed f w)as[g charge]eqn:ET;
     cbn[fst snd]in HC,HE,HT;destruct g as[g|];[|base_finish].
   assert(HG:encodingSize g<=primitive_envelope s)by(apply HT;reflexivity).
   base_child IH (@app_run_with 1(substitute_run 0)q n g u du)(normal_size q).
   base_finish.
Qed.

End PositiveNormalizationBaseResources.
Print Assumptions PositiveNormalizationBaseResources.substitution_zero_peak_work.
Print Assumptions PositiveNormalizationBaseResources.application_one_peak_work.
