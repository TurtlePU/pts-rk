(** Concrete finite auxiliary requests and their bounded native realization.
    Input bounds and independent external checking traces suffice; no supplied
    native witness or output-size bound is a request field. Assembly follows
    the existing execution history. Its method typing/admission is separate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier NamedBeta
 PositiveNormalizationNativeAssemblyBounds PositiveNormalizationNativeCheckingBounds
 PositiveNormalizationNativeBudgetBounds PositiveNormalizationLiftWitnessBounds
 PositiveNormalizationTowerCompatibility.
Import ListNotations.
Module PositiveNormalizationNativeAuxiliaryAssembly.
Import CommonCodes Core
 PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationTraceAgreement.PositiveNormalizationTraceAgreement
 PositiveNormalizationLiftRealization.PositiveNormalizationLiftRealization
 PositiveNormalizationLiftWitnessBounds.PositiveNormalizationLiftWitnessBounds
 PositiveNormalizationNativeDataBounds.PositiveNormalizationNativeDataBounds
 PositiveNormalizationNativeOperationBounds.PositiveNormalizationNativeOperationBounds
 PositiveNormalizationNativeBudgetBounds.PositiveNormalizationNativeBudgetBounds
 PositiveNormalizationNativeHistoryBounds.PositiveNormalizationNativeHistoryBounds
 PositiveNormalizationNativeCheckingBounds.PositiveNormalizationNativeCheckingBounds
 PositiveNormalizationNativeAssemblyBounds.PositiveNormalizationNativeAssemblyBounds
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationTraceBounds.PositiveNormalizationTraceBounds
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope
 PositiveNormalizationTowerCompatibility.PositiveNormalizationTowerCompatibility.

Inductive request : Type :=
| Fixed (t:Term nat 0)
| Quoted (c:code) | Generated (c:code)
| Numeral (k:nat) | Successor (k:nat) | Index (k i:nat)
| Lift n (t:Term nat n) (k:nat)
| Substitute m n (t:Term nat m) (u:Term nat n) (k:nat)
| CheckingN n (t:Term nat n) (d:NCert) (b:bool)
| CheckingA n (t:Term nat n) (d:ACert) (b:bool)
| CheckingW n (t:Term nat n) (d:WCert) (v:Term nat n) (b:bool)
| JointN n m (t:Term nat n) (d:NCert) (b:bool) (k:nat) (xi:Fin n->Fin m)
| JointA n m (t:Term nat n) (d:ACert) (b:bool) (k:nat) (xi:Fin n->Fin m)
| JointW n m (t:Term nat n) (d:WCert) (v:Term nat n) (b:bool) (k:nat) (xi:Fin n->Fin m).

Definition admissible (fixed:list(Term nat 0)) s (a:request) : Prop :=
 match a with
 | Fixed t=>In t fixed
 | Quoted c|Generated c=>code_size c<=s
 | Numeral k|Successor k=>k<=s
 | Index k i=>k<=s /\ i<=s
 | Lift _ t k=>encodingSize t<=s /\ k<=s
 | Substitute _ _ t u k=>encodingSize t<=s /\ encodingSize u<=s /\ k<=s
 | CheckingN n t d b=>NTrace n t d b /\ encodingSize t<=s /\ normal_size d<=s
 | CheckingA n t d b=>ATrace n t d b /\ encodingSize t<=s /\ atomic_size d<=s
 | CheckingW n t d v b=>WTrace n t d v b /\ encodingSize t<=s /\ step_size d<=s
 | JointN n _ t d b k xi=>NTrace n t d b /\ Numeric k xi /\ k<=s /\ encodingSize t<=s /\ normal_size d<=s
 | JointA n _ t d b k xi=>ATrace n t d b /\ Numeric k xi /\ k<=s /\ encodingSize t<=s /\ atomic_size d<=s
 | JointW n _ t d v b k xi=>WTrace n t d v b /\ Numeric k xi /\ k<=s /\ encodingSize t<=s /\ step_size d<=s
 end.
Definition realizes (a:request) (h:Term nat 0) : Prop :=
 match a with
 | Fixed t=>h=t
 | Quoted c=>h=BranchingCarrier.BranchingCarrier.quote c
 | Generated c=>h=BranchingCarrier.BranchingCarrier.generation4 c
 | Numeral k=>h=ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness k
 | Successor k=>h=ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness k
 | Index k i=>h=ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k i
 | Lift _ t k=>h=ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness k t
 | Substitute _ _ t u k=>h=ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness k u t
 | CheckingN _ t d b=>Typed ε h(NCheck false(qt t)(qN d)(pt b))
 | CheckingA _ t d b=>Typed ε h(NCheck true(qt t)(qA d)(pt b))
 | CheckingW _ t d v b=>Typed ε h(WCheck(qt t)(qW d)(qt v)(pt b))
 | JointN _ _ t d b k xi=>Typed ε h(NAt false(qn k)(qt t)(qt(rename xi t))(qN d)(pt b))
 | JointA _ _ t d b k xi=>Typed ε h(NAt true(qn k)(qt t)(qt(rename xi t))(qA d)(pt b))
 | JointW _ _ t d v b k xi=>Typed ε h(WAt(qn k)(qt t)(qt(rename xi t))(qW d)(qt v)(qt(rename xi v))(pt b))
 end.

Definition auxiliary_budget (fixed:list(Term nat 0)) s :=terms_weight fixed+quote_constant*s+
 generation_constant*s*s+binary_budget s+S s*index_frame s+lift_budget s+
 substitution_budget s+checking_budget s s+lift_checking_budget s s.
Local Opaque quote_constant generation_constant binary_budget index_frame lift_budget
 substitution_budget checking_budget lift_checking_budget.

Theorem request_realized fixed s a :admissible fixed s a ->
 exists h,realizes a h /\ encodingSize h<=auxiliary_budget fixed s.
Proof.
 destruct a;cbn[admissible realizes];intro H.
 - exists t;split;[reflexivity|];pose proof(term_in_weight 0 t fixed H);unfold auxiliary_budget;lia.
 - eexists;split;[reflexivity|];pose proof(quote_size c);unfold auxiliary_budget;nia.
 - eexists;split;[reflexivity|];pose proof(generation_size c)as HG.
   assert(HM:generation_constant*code_size c*code_size c<=generation_constant*s*s).
   { apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l|];exact H. }
   unfold auxiliary_budget;lia.
 - eexists;split;[reflexivity|];pose proof(natural_witness_size k);pose proof(binary_budget_mono k s H);unfold auxiliary_budget;lia.
 - eexists;split;[reflexivity|];pose proof(natural_successor_witness_size k);pose proof(binary_budget_mono k s H);unfold auxiliary_budget;lia.
 - destruct H as[HK HI];eexists;split;[reflexivity|].
   pose proof(index_witness_size k i s HK HI);unfold auxiliary_budget;nia.
 - destruct H as[HT HK];eexists;split;[reflexivity|].
   pose proof(lift_witness_uniform n t k s HK HT);unfold auxiliary_budget;lia.
 - destruct H as[HT[HU HK]];eexists;split;[reflexivity|].
   pose proof(substitution_witness_uniform m t n k u s HK HT HU);unfold auxiliary_budget;lia.
 - destruct H as[HT[HS HD]].
   destruct(proj1 bounded_checking_realization n t d b HT s HS HD)as[h[HH HB]].
   exists h;split;[exact HH|];pose proof(checking_budget_mono(normal_size d)s s s HD(Nat.le_refl s));unfold auxiliary_budget;lia.
 - destruct H as[HT[HS HD]].
   destruct(proj1(proj2 bounded_checking_realization)n t d b HT s HS HD)as[h[HH HB]].
   exists h;split;[exact HH|];pose proof(checking_budget_mono(atomic_size d)s s s HD(Nat.le_refl s));unfold auxiliary_budget;lia.
 - destruct H as[HT[HS HD]].
   destruct(proj2(proj2 bounded_checking_realization)n t d v b HT s HS HD)as[h[HH HB]].
   exists h;split;[exact HH|];pose proof(checking_budget_mono(step_size d)s s s HD(Nat.le_refl s));unfold auxiliary_budget;lia.
 - destruct H as[HT[HX[HK[HS HD]]]].
   destruct(proj1 bounded_trace_lift_realization n t d b HT m k xi HX s HK HS HD)as[h[HH HB]].
   exists h;split;[exact HH|];pose proof(lift_checking_budget_mono(normal_size d)s s s HD(Nat.le_refl s));unfold auxiliary_budget;lia.
 - destruct H as[HT[HX[HK[HS HD]]]].
   destruct(proj1(proj2 bounded_trace_lift_realization)n t d b HT m k xi HX s HK HS HD)as[h[HH HB]].
   exists h;split;[exact HH|];pose proof(lift_checking_budget_mono(atomic_size d)s s s HD(Nat.le_refl s));unfold auxiliary_budget;lia.
 - destruct H as[HT[HX[HK[HS HD]]]].
   destruct(proj2(proj2 bounded_trace_lift_realization)n t d v b HT m k xi HX s HK HS HD)as[h[HH HB]].
   exists h;split;[exact HH|];pose proof(lift_checking_budget_mono(step_size d)s s s HD(Nat.le_refl s));unfold auxiliary_budget;lia.
Qed.

Lemma requests_realized fixed s qs :Forall(admissible fixed s)qs ->
 exists hs,Forall2 realizes qs hs /\terms_weight hs<=length qs*auxiliary_budget fixed s.
Proof.
 intro H;induction H as[|q qs HQ HQS IH].
 - exists[];split;[constructor|reflexivity].
 - destruct(request_realized fixed s q HQ)as[h[HH HB]].
   destruct IH as[hs[HHS HBS]];exists(h::hs);split;[constructor;assumption|].
   unfold terms_weight in *;cbn[fold_right length];nia.
Qed.

(** This is the literal same constructor/spine assembly as [assemble], but
    witnesses are selected only at the finitely many nodes of the given tree.
    No choice principle or globally supplied auxiliary function is required. *)
Inductive assembled (heads:history->Term nat 0)(requests:history->list request)
 :history->Term nat 0->Prop :=
| assembled_call k fs cs ts hs:
 Forall2(assembled heads requests)cs ts ->
 Forall2 realizes(requests(Call k fs cs))hs ->
 assembled heads requests(Call k fs cs)
  (NamedBeta.NamedBeta.apply_spine(heads(Call k fs cs))
   (map BranchingCarrier.BranchingCarrier.quote fs++ts++hs)).

Theorem requests_assembled fixed s heads requests D K :
 (forall h,encodingSize(heads h)<=D) ->
 (forall h,Forall(admissible fixed s)(requests h)) ->
 (forall h,length(requests h)<=K) ->forall h,
 exists t,assembled heads requests h t /\encodingSize t+1<=
 (D+1+2*K*auxiliary_budget fixed s)*history_calls h+
 (quote_constant+1)*history_volume h.
Proof.
 intros HD HA HK;apply history_induction;intros k fs cs IH.
 assert(HChildren:exists ts,Forall2(assembled heads requests)cs ts /\
  length cs+terms_weight ts<=
  (D+1+2*K*auxiliary_budget fixed s)*fold_right(fun h z=>history_calls h+z)0 cs+
  (quote_constant+1)*fold_right(fun h z=>history_volume h+z)0 cs).
 { induction IH as[|c cs HC HCS IH].
   - exists[];split;[constructor|];unfold terms_weight;cbn[length fold_right];lia.
   - destruct HC as[t[HT HB]];destruct IH as[ts[HTS HBS]].
     exists(t::ts);split;[constructor;assumption|].
     unfold terms_weight in *;cbn[length fold_right];nia. }
 destruct HChildren as[ts[HTS HBS]].
 destruct(requests_realized fixed s(requests(Call k fs cs))(HA _))as[hs[HHS HBA]].
 exists(NamedBeta.NamedBeta.apply_spine(heads(Call k fs cs))
   (map BranchingCarrier.BranchingCarrier.quote fs++ts++hs));split.
 - constructor;assumption.
 - pose proof(HD(Call k fs cs));pose proof(HK(Call k fs cs)).
   pose proof(terms_weight_length _ hs);pose proof(quoted_fields_weight fs).
   pose proof(fields_positive fs);pose proof(Forall2_length HTS).
   change(encodingSize(NamedBeta.NamedBeta.apply_spine(heads(Call k fs cs))
    (map BranchingCarrier.BranchingCarrier.quote fs++ts++hs))+1<=
    (D+1+2*K*auxiliary_budget fixed s)*(1+fold_right(fun h z=>history_calls h+z)0 cs)+
    (quote_constant+1)*(fields_volume fs+fold_right(fun h z=>history_volume h+z)0 cs)).
   rewrite apply_spine_size,!app_length,!map_length,!terms_weight_append.
   unfold fields_volume in *;nia.
Qed.

Corollary requests_assembled_peak fixed s heads requests D K h R :
 (forall x,encodingSize(heads x)<=D) ->
 (forall x,Forall(admissible fixed s)(requests x)) ->
 (forall x,length(requests x)<=K) ->history_peak h<=R ->
 exists t,assembled heads requests h t /\encodingSize t<=
 history_calls h*(D+1+(quote_constant+1)*R+2*K*auxiliary_budget fixed s).
Proof.
 intros HD HA HK HR;destruct(requests_assembled fixed s heads requests D K HD HA HK h)as[t[HT HB]].
 exists t;split;[exact HT|];pose proof(history_volume_cap h R HR);nia.
Qed.

(** The fixed seed consists only of the literal method/auxiliary constants.
    The history contributes its existing call/field caps, not a new success
    predicate. Numerical literals decoded from R units of stored code use the
    independently proved unary allowance P(2^R). *)
Definition assembly_constant (fixed:list(Term nat 0)) D K :=checking_native_constant+
 terms_weight fixed+D+K+quote_constant+1.
Definition assembly_input R :=primitive_envelope(2^R).
Definition assembly_cap fixed D K R :=
 peak_cap(2*assembly_input R+14)(assembly_constant fixed D K+assembly_input R).

Local Opaque native_constant point_weight checking_head_weight.
Theorem auxiliary_budget_iteration fixed s x:
 checking_native_constant+terms_weight fixed<=x ->s<=x ->
 auxiliary_budget fixed s<=peak_cap(2*s+13)x.
Proof.
 intros HD HS.
 assert(HC:checking_native_constant<=x)by lia.
 assert(HN:native_constant<=x).
 { unfold checking_native_constant in HC;lia. }
 pose proof(native_constants x HN)as HConsts;decompose[and]HConsts.
 pose proof(binary_budget_iteration x s HN HS)as HB.
 pose proof(index_budget_iteration x s HN HS)as HI.
 pose proof(lift_budget_iteration x s HN HS)as HL.
 pose proof(substitution_budget_iteration x s HN HS)as HU.
 pose proof(checking_budget_iteration s s x HC HS HS)as HCk.
 pose proof(lift_checking_budget_iteration s s x HN HS HS)as HJ.
 pose proof(primitive_polynomial x)as HP.
 pose proof(primitive_cube x)as HP3.
 assert(HQ:quote_constant*s<=peak_cap 1 x)by(change(quote_constant*s<=primitive_envelope x);nia).
 assert(HG:generation_constant*s*s<=peak_cap 1 x).
 { change(generation_constant*s*s<=primitive_envelope x).
   eapply Nat.le_trans with(m:=x*x*x).
   - apply Nat.mul_le_mono;[apply Nat.mul_le_mono|];lia.
   - nia. }
 pose proof(peak_cap_input(2*s+12)x).
 pose proof(peak_cap_depth_mono 1(2*s+12)x ltac:(lia)).
 pose proof(peak_cap_depth_mono 4(2*s+12)x ltac:(lia)).
 pose proof(peak_cap_depth_mono 7(2*s+12)x ltac:(lia)).
 pose proof(peak_cap_depth_mono 8(2*s+12)x ltac:(lia)).
 pose proof(peak_cap_depth_mono(2*s+11)(2*s+12)x ltac:(lia)).
 pose proof(cap_scale(2*s+12)x ltac:(lia)).
 unfold auxiliary_budget;replace(2*s+13)with(S(2*s+12))by lia;lia.
Qed.

Theorem requests_assembled_resource fixed heads requests D K h R:
 (forall x,encodingSize(heads x)<=D) ->
 (forall x,Forall(admissible fixed(assembly_input R))(requests x)) ->
 (forall x,length(requests x)<=K) ->history_calls h<=R ->history_peak h<=R ->
 exists t,assembled heads requests h t /\encodingSize t<=assembly_cap fixed D K R.
Proof.
 intros HD HA HK HC HR.
 destruct(requests_assembled_peak fixed(assembly_input R)heads requests D K h R HD HA HK HR)as[t[HT HB]].
 exists t;split;[exact HT|].
 set(s:=assembly_input R);set(x:=assembly_constant fixed D K+s).
 assert(HS:s<=x)by(unfold x;lia).
 assert(HConst:checking_native_constant+terms_weight fixed<=x)by(unfold x,assembly_constant;lia).
 pose proof(auxiliary_budget_iteration fixed s x HConst HS)as HAux.
 pose proof(peak_cap_input(2*s+13)x)as HX.
 assert(HR':R<=s).
 { unfold s,assembly_input;pose proof(two_power_large R);pose proof(primitive_envelope_inflation(2^R));lia. }
 assert(HAll:D<=x /\K<=x /\quote_constant<=x)by(unfold x,assembly_constant;repeat split;lia).
 destruct HAll as[HDD[HKK HQQ]].
 assert(HB':encodingSize t<=peak_cap(2*s+13)x*
  (peak_cap(2*s+13)x+1+(peak_cap(2*s+13)x+1)*peak_cap(2*s+13)x+
    2*peak_cap(2*s+13)x*peak_cap(2*s+13)x)).
 { eapply Nat.le_trans;[exact HB|];apply Nat.mul_le_mono;[lia|].
   apply Nat.add_le_mono;[apply Nat.add_le_mono;[lia|apply Nat.mul_le_mono;lia]|].
   apply Nat.mul_le_mono;[lia|exact HAux]. }
 unfold assembly_cap;fold s x;replace(2*s+14)with(S(2*s+13))by lia;rewrite peak_cap_succ.
 eapply Nat.le_trans;[exact HB'|].
 unfold primitive_envelope;cbn[Nat.pow];nia.
Qed.

Lemma assembly_input_exponential R:assembly_input R<=2^(5*R+9).
Proof.
 unfold assembly_input,primitive_envelope.
 pose proof(two_power_positive R).
 eapply Nat.le_trans with(m:=16*(2*2^R)^5).
 - apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;lia.
 - rewrite Nat.pow_mul_l,<-Nat.pow_mul_r.
   replace(5*R+9)with(R*5+9)by lia;rewrite Nat.pow_add_r.
   cbn[Nat.pow];nia.
Qed.
Theorem assembly_cap_elementary fixed D K R:
 assembly_cap fixed D K R<=
 2^(2^(2^(assembly_constant fixed D K+5*R+16))).
Proof.
 unfold assembly_cap;eapply Nat.le_trans;[apply peak_cap_elementary|].
 apply Nat.pow_le_mono_r;[lia|];apply Nat.pow_le_mono_r;[lia|].
 pose proof(assembly_input_exponential R)as HI.
 set(c:=assembly_constant fixed D K).
 pose proof(two_power_large c);pose proof(two_power_positive c).
 pose proof(two_power_positive(5*R)).
 replace(c+5*R+16)with(c+(5*R)+16)by lia.
 rewrite(Nat.pow_add_r 2(5*R)9)in HI;change(2^9)with 512 in HI.
 rewrite(Nat.pow_add_r 2(c+5*R)16),(Nat.pow_add_r 2 c(5*R)).
 change(2^16)with(128*512).
 assert(HA:1<=2^c*2^(5*R))by nia.
 assert(HC:c<=2^c*2^(5*R))by nia.
 assert(HS:assembly_input R<=512*(2^c*2^(5*R)))by nia.
 nia.
Qed.

Theorem assembly_cap_tower fixed D K R h seed:
 assembly_constant fixed D K<=seed ->R<=tower h seed ->
 assembly_cap fixed D K R<=tower(h+4)(seed+6).
Proof.
 intros HD HR;eapply Nat.le_trans;[apply assembly_cap_elementary|].
 assert(HL:assembly_constant fixed D K+5*R+16<=tower 1(tower h seed+6)).
 { eapply Nat.le_trans;[|apply linear_tower].
   pose proof(tower_input h seed);nia. }
 change(tower 3(assembly_constant fixed D K+5*R+16)<=tower(h+4)(seed+6)).
 eapply Nat.le_trans;[apply tower_monotone;exact HL|].
 change(tower 4(tower h seed+6)<=tower(h+4)(seed+6)).
 apply tower_fixed_extension.
Qed.

Corollary requests_assembled_tower fixed heads requests D K h R height seed:
 (forall x,encodingSize(heads x)<=D) ->
 (forall x,Forall(admissible fixed(assembly_input R))(requests x)) ->
 (forall x,length(requests x)<=K) ->history_calls h<=R ->history_peak h<=R ->
 assembly_constant fixed D K<=seed ->R<=tower height seed ->
 exists t,assembled heads requests h t /\encodingSize t<=tower(height+4)(seed+6).
Proof.
 intros HD HA HK HC HP HS HR.
 destruct(requests_assembled_resource fixed heads requests D K h R HD HA HK HC HP)as[t[HT HB]].
 exists t;split;[exact HT|];eapply Nat.le_trans;[exact HB|apply assembly_cap_tower;assumption].
Qed.

End PositiveNormalizationNativeAuxiliaryAssembly.
Print Assumptions PositiveNormalizationNativeAuxiliaryAssembly.request_realized.
Print Assumptions PositiveNormalizationNativeAuxiliaryAssembly.requests_assembled_peak.
Print Assumptions PositiveNormalizationNativeAuxiliaryAssembly.requests_assembled_tower.
