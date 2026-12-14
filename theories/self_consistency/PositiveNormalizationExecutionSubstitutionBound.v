(** Generic resource bound for the actual three mutually recursive
    substitution workers, including failures. The callback bound is discharged
    by the stage induction; no output checking or successful return is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
 PositiveNormalizationCertificates PositiveNormalizationSerialization
 PositiveNormalizationStratified PositiveNormalizationSyntaxBounds
 PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecution PositiveNormalizationExecutionEnvelope.
Import ListNotations.
Module PositiveNormalizationExecutionSubstitutionBound.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationStratified.PositiveNormalizationStratified
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecution.PositiveNormalizationExecution
 PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope.

Lemma code_positive c : 1<=code_size c.
Proof. destruct c;cbn[code_size];lia. Qed.
Lemma local_linear s : 8*s+8<=primitive_envelope s.
Proof. unfold primitive_envelope;cbn[Nat.pow];nia. Qed.
Lemma witness_depth_size w : witness_depth w<=code_size(encodeW w).
Proof. induction w;cbn[witness_depth encodeW code_size];lia. Qed.

Definition sub_inside B k s := iterate(sub_step B)(2*(k-1))(primitive_envelope s).
Lemma sub_inside_large B k s : primitive_envelope s<=sub_inside B k s.
Proof. apply iterate_inflation,sub_step_inflation. Qed.
Lemma sub_inside_child B k j s : j<k ->
 iterate(sub_step B)(2*j)(primitive_envelope s)<=sub_inside B k s.
Proof. intro H;apply iterate_steps;[apply sub_step_inflation|lia]. Qed.
Lemma sub_inside_finish B k s : monotone B -> 1<=k ->
 sub_step B(sub_inside B k s)<=iterate(sub_step B)(2*k)s.
Proof.
 intros HM HK;unfold sub_inside.
 eapply Nat.le_trans with(m:=sub_step B(iterate(sub_step B)(2*(k-1))(sub_step B s))).
 - apply sub_step_mono;[exact HM|].
   apply iterate_mono;[now apply sub_step_mono|apply sub_step_local].
 - rewrite iterate_commute.
   change(iterate(sub_step B)(S(S(2*(k-1))))s<=iterate(sub_step B)(2*k)s).
   apply iterate_steps;[apply sub_step_inflation|lia].
Qed.

Lemma record_resource_bound A(enc:A->code) k stage m n p q
 (t:Term nat p)(d:code)(u:Term nat q)(du:NCert) out charge cs extra s L :
 inputs_bounded stage m n(encodingSize t)(code_size d)
   (encodingSize u)(code_size(encodeN du))s ->
 s<=L ->1<=L ->charge<=L ->output_size enc out<=L ->
 fields_volume extra<=L ->children_resource cs<=3*L ->
 run_resource enc(wrap k(fields stage m n(encode_term t)d(encode_term u)
   (encodeN du)(optional enc out)extra)out charge cs)<=primitive_envelope L.
Proof.
 intros H HS HL HC HO HE HCS;unfold inputs_bounded in H;decompose[and]H.
 unfold fields,optional;eapply frame_resource_bound with(s:=s);try eassumption.
 - pose proof(serialized_term_bound _ t);nia.
 - pose proof(serialized_term_bound _ u);nia.
Qed.

Lemma target_data w n(t:Term nat n)s :
 code_size(encodeW w)<=s -> encodingSize t<=s ->
 snd(witness_target_costed t w)<=primitive_envelope s /\
 output_size encode_term(fst(witness_target_costed t w))<=primitive_envelope s+2 /\
 (forall v,fst(witness_target_costed t w)=Some v ->encodingSize v<=primitive_envelope s).
Proof.
 intros HW HT;split.
 - apply target_charge_uniform;[pose proof(witness_depth_size w);lia|exact HT].
 - pose proof(witness_target_costed_correct w n t)as E.
   destruct(witness_target_costed t w)as[o c];cbn[fst]in *;split.
   + destruct o as[v|];cbn[output_size];[|lia].
     pose proof(serialized_target_uniform w n t v s (eq_sym E) HT);lia.
   + intros v HV;rewrite E in HV.
     pose proof(witness_target_encoding w n t v HV)as H.
     eapply Nat.le_trans;[exact H|].
     eapply Nat.le_trans;[apply Nat.pow_le_mono_l;exact HT|].
     unfold primitive_envelope;cbn[Nat.pow];nia.
Qed.
Lemma subst_data m n(t:Term nat(S m+n))(u:Term nat n)s :
 m<=s ->encodingSize t<=s ->encodingSize u<=s ->
 encodingSize(fst(subst_at_costed m n t u))<=primitive_envelope s /\
 snd(subst_at_costed m n t u)<=primitive_envelope s.
Proof.
 intros HM HT HU;split.
 - rewrite subst_at_costed_correct.
   eapply Nat.le_trans;[exact(encoding_subst_at_uniform m n t u s HM HT HU)|].
   unfold primitive_envelope;cbn[Nat.pow];nia.
 - now apply subst_at_charge_uniform.
Qed.

Ltac setup_sub K :=
 lazymatch goal with HBM:monotone ?B,H:inputs_bounded _ _ _ _ _ _ _ ?s|-_=>
 let C:=fresh "C"in
 set(C:=sub_inside B K s);
 assert(HP:primitive_envelope s<=C)by apply sub_inside_large;
 pose proof(primitive_envelope_inflation s)as HS;
 assert(HSC:s<=C)by lia;
 pose proof(local_linear C)as HLC;
 eapply Nat.le_trans with(m:=sub_step B C);
 [unfold sub_step|unfold C;apply sub_inside_finish;[exact HBM|apply code_positive]]
 end.
Ltac input_parts :=
 lazymatch goal with H:inputs_bounded _ _ _ _ _ _ _ _|-_=>
 pose proof H as HI;unfold inputs_bounded in HI;
 destruct HI as[Hpos[Hstage[Hm[Hn[Ht[Hd[Hu Hdu]]]]]]]
 end.
Ltac bound_child IH r enc kchild :=
 lazymatch goal with C:=sub_inside ?B ?K ?s|-_=>
 let HX:=fresh "HX"in let HO:=fresh "HO"in let HC:=fresh "HC"in
 assert(HX:run_resource enc r<=C)by
 (eapply Nat.le_trans with(m:=iterate(sub_step B)(2*kchild)(primitive_envelope s));
  [apply IH;unfold inputs_bounded;cbn[encodingSize encodeN encodeA encodeW code_size]in *;repeat split;try lia;
   try match goal with |- @encodingSize _ ?t <= ?v =>
     let T:=type of t in lazymatch T with Term nat ?n=>change(@encodingSize n t<=v);lia end
   end
  |unfold C;apply sub_inside_child;cbn[encodeN encodeA encodeW code_size];lia]);
 pose proof(output_resource_bound _ enc r)as HO;
 pose proof(child_resource_bound _ enc r)as HC
 end.
Ltac finish_record :=
 lazymatch goal with C:=sub_inside ?B _ ?s,H:inputs_bounded _ _ _ _ _ _ _ ?s|-_=>
 unfold normal_record,atomic_record,step_record;
 eapply record_resource_bound with(s:=s)(L:=primitive_envelope C+B(primitive_envelope C));
 [exact H|lia|lia|try lia|idtac|idtac|idtac];
 cbn[fields_volume children_resource fold_right output_size optional option_map pair_out
     encodeN encodeA encodeW code_size encode_atomic forget_atomic]in *;try lia
 end.

Theorem sub_runs_bound stage ap B : monotone B ->
 (forall n d f u du s,
   inputs_bounded stage 0 n(encodingSize f)(code_size(encodeN d))
     (encodingSize u)(code_size(encodeN du))s ->
   run_resource encodeN(ap n d f u du)<=B s) ->
 (forall d m n t u du s,
   inputs_bounded stage m n(encodingSize t)(code_size(encodeN d))
     (encodingSize u)(code_size(encodeN du))s ->
   run_resource encodeN(@subN_run_with stage ap d m n t u du)
     <=iterate(sub_step B)(2*code_size(encodeN d))s) /\
 (forall d m n t u du s,
   inputs_bounded stage m n(encodingSize t)(code_size(encodeA d))
     (encodingSize u)(code_size(encodeN du))s ->
   run_resource encode_atomic(@subA_run_with stage ap d m n t u du)
     <=iterate(sub_step B)(2*code_size(encodeA d))s) /\
 (forall d m n t u du s,
   inputs_bounded stage m n(encodingSize t)(code_size(encodeW d))
     (encodingSize u)(code_size(encodeN du))s ->
   run_resource encodeW(@subW_run_with stage ap d m n t u du)
     <=iterate(sub_step B)(2*code_size(encodeW d))s).
Proof.
 intros HBM HAP;apply certificates_induction.
 - intros a IH m n t u du s H;input_parts.
   setup_sub(code_size(encodeN(NAtomic a))).
   cbn[subN_run_with];set(x:=@subA_run_with stage ap a m n t u du).
   bound_child IH x encode_atomic (code_size(encodeA a)).
   destruct(outcome x)as[[a'|d']|]eqn:E;
   cbn[output_size encode_atomic code_size]in *;finish_record;lia.
 - intros da IHA db IHB m n t u du s H;input_parts.
   setup_sub(code_size(encodeN(NLambda da db))).
   destruct t;cbn[subN_run_with];try(finish_record;lia).
   set(x:=@subN_run_with stage ap da m n t1 u du).
   set(y:=@subN_run_with stage ap db (S m)n t2 u du).
   bound_child IHA x encodeN(code_size(encodeN da)).
   bound_child IHB y encodeN(code_size(encodeN db)).
   destruct(outcome x)eqn:EX;destruct(outcome y)eqn:EY;
   cbn[output_size]in *;finish_record;lia.
 - intros w IHW q IHQ m n t u du s H;input_parts.
   setup_sub(code_size(encodeN(NExpand w q))).
   pose proof(target_data w _ t s ltac:(cbn[encodeN code_size]in Hd;lia)Ht)as[HTC[HTO HTE]].
   cbn[subN_run_with];destruct(witness_target_costed t w)as[v charge]eqn:ET;
   cbn[fst snd]in *;destruct v as[v|].
   + assert(HV:encodingSize v<=primitive_envelope s)by(apply HTE;reflexivity).
     set(x:=@subW_run_with stage ap w m n t u du).
     set(y:=@subN_run_with stage ap q m n v u du).
     bound_child IHW x encodeW(code_size(encodeW w)).
     bound_child IHQ y encodeN(code_size(encodeN q)).
     destruct(outcome x)eqn:EX;destruct(outcome y)eqn:EY;
     cbn[output_size]in *;finish_record;
       rewrite ?output_encoding_size;cbn[output_size]in *;lia.
   + finish_record;lia.
 - intros m n t u du s H;input_parts.
   setup_sub(code_size(encodeA ASort)).
   destruct t;cbn[subA_run_with];finish_record;lia.
 - intros m n t u du s H;input_parts.
   setup_sub(code_size(encodeA AVar)).
   destruct t;cbn[subA_run_with];try(finish_record;lia).
   destruct(cut_variable m n f);finish_record;lia.
 - intros da IHA db IHB m n t u du s H;input_parts.
   setup_sub(code_size(encodeA(AProduct da db))).
   destruct t;cbn[subA_run_with];try(finish_record;lia).
   set(x:=@subN_run_with stage ap da m n t1 u du).
   set(y:=@subN_run_with stage ap db (S m)n t2 u du).
   bound_child IHA x encodeN(code_size(encodeN da)).
   bound_child IHB y encodeN(code_size(encodeN db)).
   destruct(outcome x)eqn:EX;destruct(outcome y)eqn:EY;
   cbn[output_size]in *;finish_record;lia.
 - intros df IHF dx IHX m n t u du s H;input_parts.
   setup_sub(code_size(encodeA(AApplication df dx))).
   destruct t;cbn[subA_run_with];try(finish_record;lia).
   set(h:=@subA_run_with stage ap df m n t1 u du).
   set(a:=@subN_run_with stage ap dx m n t2 u du).
   bound_child IHF h encode_atomic(code_size(encodeA df)).
   bound_child IHX a encodeN(code_size(encodeN dx)).
   destruct(outcome h)as[[q|q]|]eqn:EH;destruct(outcome a)as[qx|]eqn:EA;
   cbn[output_size encode_atomic code_size]in *;try(finish_record;lia).
   pose proof(subst_data m n t1 u s Hm ltac:(cbn[encodingSize]in Ht;lia)Hu)as[HF CF].
   pose proof(subst_data m n t2 u s Hm ltac:(cbn[encodingSize]in Ht;lia)Hu)as[HArgEncoding CX].
   destruct(subst_at_costed m n t1 u)as[f' cf]eqn:EF;
   destruct(subst_at_costed m n t2 u)as[x' cx]eqn:EX;cbn[fst snd]in *.
   set(z:=ap(m+n)q f' x' qx).
   assert(HZ:run_resource encodeN z<=B(primitive_envelope C)).
   { apply HAP;unfold inputs_bounded;repeat split;try lia. }
   pose proof(output_resource_bound _ encodeN z)as HOZ.
   pose proof(child_resource_bound _ encodeN z)as HCZ.
   destruct(outcome z)eqn:EZ;cbn[output_size]in *;finish_record;lia.
 - intros da IHA dx IHX m n t u du s H;input_parts.
   setup_sub(code_size(encodeW(WBeta da dx))).
   destruct t;cbn[subW_run_with];try(finish_record;lia).
   destruct t1;cbn[subW_run_with];try(finish_record;lia).
   set(a:=@subN_run_with stage ap da m n t1_1 u du).
   set(v:=@subN_run_with stage ap dx m n t2 u du).
   bound_child IHA a encodeN(code_size(encodeN da)).
   bound_child IHX v encodeN(code_size(encodeN dx)).
   destruct(outcome a)eqn:EA;destruct(outcome v)eqn:EV;
   cbn[output_size]in *;finish_record;lia.
 - intros w IH m n t u du s H;input_parts.
   setup_sub(code_size(encodeW(WFunction w))).
   destruct t;cbn[subW_run_with];try(finish_record;lia).
   set(h:=@subW_run_with stage ap w m n t1 u du).
   bound_child IH h encodeW(code_size(encodeW w)).
   destruct(outcome h)eqn:EH;cbn[output_size]in *;finish_record;lia.
Qed.

Corollary substitution_worker_budget stage ap B : monotone B ->
 (forall n d f u du s,
   inputs_bounded stage 0 n(encodingSize f)(code_size(encodeN d))
     (encodingSize u)(code_size(encodeN du))s ->
   run_resource encodeN(ap n d f u du)<=B s) ->
 forall m n d t u du s,
 inputs_bounded stage m n(encodingSize t)(code_size(encodeN d))
   (encodingSize u)(code_size(encodeN du))s ->
 run_resource encodeN(sub_run stage ap m n d t u du)<=substitution_budget B s.
Proof.
 intros HM HA m n d t u du s H.
 eapply Nat.le_trans;[exact(proj1(sub_runs_bound stage ap B HM HA)d m n t u du s H)|].
 unfold substitution_budget;apply iterate_steps;[apply sub_step_inflation|].
 unfold inputs_bounded in H;decompose[and]H;lia.
Qed.
End PositiveNormalizationExecutionSubstitutionBound.
Print Assumptions PositiveNormalizationExecutionSubstitutionBound.sub_runs_bound.
Print Assumptions PositiveNormalizationExecutionSubstitutionBound.substitution_worker_budget.
