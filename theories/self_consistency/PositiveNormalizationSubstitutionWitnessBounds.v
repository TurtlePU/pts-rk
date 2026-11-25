(** Bounded closed witnesses for the existing successful native stage-zero
    substitution histories. Bounds use the actual raw execution's field peak
    and an independently realized replacement checking trace. No output checking
    premise, internal admission, or higher-stage native implementation is supplied. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution
 PositiveNormalizationSubstitutionRealization PositiveNormalizationSubstitutionBounds
 PositiveNormalizationNativeDataBounds PositiveNormalizationNativeOperationBounds
 PositiveNormalizationNativeHistoryBounds PositiveNormalizationLiftWitnessBounds
 PositiveNormalizationExecution PositiveNormalizationExecutionTrace
 PositiveNormalizationExecutionEnvelope PositiveNormalizationPeakEnvelope
 ResourceSourceSubstitutionRealization NamedBeta NamedTemplates.
Import ListNotations.
Local Infix "◁ᵢ" := (subst_at) (at level 45, left associativity).

Module PositiveNormalizationSubstitutionWitnessBounds.
Import CommonCodes Core Structural
 PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationStratified.PositiveNormalizationStratified
 PositiveNormalizationTraceAgreement.PositiveNormalizationTraceAgreement
 PositiveNormalizationSubstitutionHistory.PositiveNormalizationSubstitutionHistory
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationSubstitutionRealization.PositiveNormalizationSubstitutionRealization
 PositiveNormalizationLiftRealization.PositiveNormalizationLiftRealization
 PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution
 PositiveNormalizationNativeDataBounds.PositiveNormalizationNativeDataBounds
 PositiveNormalizationNativeOperationBounds.PositiveNormalizationNativeOperationBounds
 PositiveNormalizationNativeHistoryBounds.PositiveNormalizationNativeHistoryBounds
 PositiveNormalizationLiftWitnessBounds.PositiveNormalizationLiftWitnessBounds
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationExecution.PositiveNormalizationExecution
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope.
Import PositiveNormalizationSubstitutionRealization.PositiveNormalizationSubstitutionRealization.

Definition native_cap R := peak_cap 4(2^R).
Definition replacement_endpoint :=
 PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint false
 PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN.
Definition replacement_budget R := encodingSize replacement_endpoint+6+
 5*field_cap(native_cap R)+point_weight+lift_checking_budget R(native_cap R).
Definition history_constructor_weight := terms_weight(map constructor rules).
Definition history_frame R := 100*(1+history_constructor_weight+point_weight+
 field_cap(native_cap R)+binary_budget(native_cap R)+
 generation_constant*(3*native_cap R)^2+S(native_cap R)*index_frame(native_cap R)+
 PositiveNormalizationNativeOperationBounds.PositiveNormalizationNativeOperationBounds.substitution_budget(native_cap R)+replacement_budget R).

Lemma native_cap_input R : R<=native_cap R /\ 2^R<=native_cap R /\ 1<=native_cap R.
Proof.
 pose proof(two_power_large R);pose proof(two_power_positive R).
 pose proof(peak_cap_input 4(2^R));unfold native_cap;repeat split;lia.
Qed.
Lemma native_cap_local R k : k<=4 ->peak_cap k(2^R)<=native_cap R.
Proof. intro H;apply peak_cap_depth_mono;exact H. Qed.
Lemma current_encoding m n(u:Term nat n) :
 encodingSize(current m u)<=encodingSize u+m*nodes u.
Proof.
 rewrite current_up;apply encoding_rename;intro i.
 assert(E:indexSize(@up m n i)=m+indexSize i).
 { induction m;[reflexivity|].
   change(S(indexSize(@up m n i))=S(m+indexSize i));now rewrite IHm. }
 lia.
Qed.
Lemma current_uniform m n(u:Term nat n)s :
 m<=s ->encodingSize u<=s ->encodingSize(current m u)<=primitive_envelope s.
Proof.
 intros HM HU;pose proof(current_encoding m n u);pose proof(nodes_encoding n u).
 unfold primitive_envelope;cbn[Nat.pow];nia.
Qed.
Lemma subst_uniform m n(t:Term nat(S m+n))(u:Term nat n)s :
 m<=s ->encodingSize t<=s ->encodingSize u<=s ->
 encodingSize(t ◁ᵢ u)<=primitive_envelope s.
Proof.
 intros HM HT HU;pose proof(encoding_subst_at_uniform m n t u s HM HT HU).
 unfold primitive_envelope;cbn[Nat.pow];nia.
Qed.
Lemma history_constructor_bound r : encodingSize(constructor r)<=history_constructor_weight.
Proof. apply term_in_weight,in_map;destruct r;cbn[rules In];auto 13. Qed.

Lemma bounded_replacement_package n(u:Term nat n)du c R :
 NTrace n u du c ->encodingSize u<=native_cap R ->normal_size du<=R ->
 exists hc hl,
 Typed ε hc(native_check(qt u)(qN du)(pt c)) /\
 Typed ε hl(NAt false(qn 0)(qt u)(qt(shift u))(qN du)(pt c)) /\
 encodingSize hc<=replacement_budget R /\ encodingSize hl<=replacement_budget R.
Proof.
 intros H HU HD;destruct(native_cap_input R)as[HR[HC HPos]].
 destruct(proj1 bounded_trace_lift_realization _ _ _ _ H (S n)0 fsucc
  (fun i=>eq_refl)(native_cap R)ltac:(lia)HU ltac:(lia))as[hl[Hhl HSize]].
 assert(HL:encodingSize hl<=lift_checking_budget R(native_cap R)).
 { eapply Nat.le_trans;[exact HSize|apply lift_checking_budget_mono;lia]. }
 exists(NamedBeta.NamedBeta.apply_spine replacement_endpoint
  [qn 0;qt u;qt(shift u);qN du;pt c;hl]),hl.
 split.
 - unfold replacement_endpoint;eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.inputs
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN)(e:=fun _=>None)
  (F:=PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint_type false
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN)
  (body:=napps(NClosed(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN))[NVar 1;NVar 3;NVar 4]).
  + unfold PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.inputs,
     PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.indices;
    repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps fold_left
       PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.C
       PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.B];
      rewrite ?lift_closed_zero;reflexivity|
      rewrite ?lift_closed_zero;first[exact Hhl|apply BranchingCarrier.BranchingCarrier.quote_typed|
       apply GuardedTables.GuardedTables.point_typed]|]);constructor.
  + apply NamedTemplates.NamedTemplates.close_evaluate.
  + cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps fold_left
     native_check NamedBeta.NamedBeta.apply_spine];rewrite ?lift_closed_zero;reflexivity.
  + apply PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint_typed.
 - split;[exact Hhl|];split.
  + rewrite apply_spine_size;cbn[terms_weight fold_right length].
    pose proof(qn_size 0(native_cap R)ltac:(lia));pose proof(qt_size n u(native_cap R)HU).
    pose proof(qt_renamed_size n u(S n)0 fsucc(native_cap R)(fun i=>eq_refl)HU)as HQ.
    change(encodingSize(qt(shift u))<=field_cap(native_cap R))in HQ.
    pose proof(qN_size du(native_cap R)ltac:(lia));pose proof(point_bound c).
    unfold replacement_budget;lia.
  + unfold replacement_budget;lia.
Qed.

Lemma normal_returned m n d(t:Term nat(S m+n))(u:Term nat n)du out : subN_with reject_app d t u du=Some out ->
 normal_size out<=normal_size d*normal_size du.
Proof.
 intro H;apply(successful_nh_bound m n d t u du out);apply nh_iff;exact H.
Qed.
Lemma atomic_returned m n d(t:Term nat(S m+n))(u:Term nat n)du out : subA_with reject_app d t u du=Some out ->
 atomic_result_size out<=atomic_size d*normal_size du.
Proof. intro H;apply(successful_ah_bound m n d t u du out);now apply ah_iff. Qed.
Lemma step_returned m n d(t:Term nat(S m+n))(u:Term nat n)du out : subW_with reject_app d t u du=Some out ->
 step_size out<=step_size d*normal_size du.
Proof. intro H;apply(successful_wh_bound m n d t u du out);now apply wh_iff. Qed.

Lemma bounded_build r args env T B :
 NamedBeta.NamedBeta.NamedSpine ε(constructor_args r)(fun _=>None)args env ->
 NamedTemplates.NamedTemplates.evaluate
  (conclusion(family_template lift_family HN)(family_template lift_family HA)
    (family_template lift_family HM)(family_template lift_family HW)r)env=Some T ->
 encodingSize(NamedBeta.NamedBeta.apply_spine(constructor r)args)<=B ->
 Typed ε(NamedBeta.NamedBeta.apply_spine(constructor r)args)T /\
 encodingSize(NamedBeta.NamedBeta.apply_spine(constructor r)args)<=B.
Proof. intros HA HT HB;split;[eapply build; eassumption|exact HB]. Qed.
Lemma keep_size h A B C :
 (Typed ε h A->Typed ε h B) ->
 (Typed ε h A /\ encodingSize h<=C) ->(Typed ε h B /\ encodingSize h<=C).
Proof. intros H [HT HS];split;auto. Qed.

Definition NBounded m n d(t:Term nat(S m+n))(u:Term nat n)du out c R :=
 exists e h,NTrace(m+n)(t ◁ᵢ u)out e /\
 Typed ε h(At NK(qn m)(qt(current m u))(qN du)(pt c)
  (qt t)(qN d)(qt(t ◁ᵢ u))(qN out)(pt e)) /\
 encodingSize h<=normal_size d*history_frame R.
Definition ABounded m n d(t:Term nat(S m+n))(u:Term nat n)du out c R :=
 match out with
 |inl a=>exists e h,ATrace(m+n)(t ◁ᵢ u)a e /\
  Typed ε h(At AK(qn m)(qt(current m u))(qN du)(pt c)
   (qt t)(qA d)(qt(t ◁ᵢ u))(qA a)(pt e)) /\
  encodingSize h<=atomic_size d*history_frame R
 |inr q=>exists e h,NTrace(m+n)(t ◁ᵢ u)q e /\
  Typed ε h(At MK(qn m)(qt(current m u))(qN du)(pt c)
   (qt t)(qA d)(qt(t ◁ᵢ u))(qN q)(pt e)) /\
  encodingSize h<=atomic_size d*history_frame R end.
Definition WBounded m n w(t:Term nat(S m+n))(u:Term nat n)du out c R :=
 exists v e h,witness_target t w=Some v /\
 WTrace(m+n)(t ◁ᵢ u)out(v ◁ᵢ u)e /\
 Typed ε h(Wat(qn m)(qt(current m u))(qN du)(pt c)
  (qt t)(qW w)(qt(t ◁ᵢ u))(qW out)(pt e)(qt v)(qt(v ◁ᵢ u))) /\
 encodingSize h<=step_size w*history_frame R.

Local Opaque family_template family_template_with_families
 PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.history constructor
 replacement_endpoint GuardedTables.GuardedTables.point.

Ltac native_fill_spine := unfold constructor_args,constructor_args_with,
 constructor_args_with_families,args_with_families,common;
 repeat(eapply NamedBeta.NamedBeta.named_spine_cons;[field_value|quoted|]);
 apply NamedBeta.NamedBeta.named_spine_nil.

Ltac native_setup bound :=
 lazymatch goal with HR:field_peak _<= ?R|-_=>
 let HV:=fresh "HVolume"in pose proof bound as HV;
 assert(HV':_<=R)by(eapply Nat.le_trans;[exact HV|exact HR]);clear HV;
 lazymatch type of HV' with
 input_volume 0 ?m ?n(encode_term ?t)?d(encode_term ?u)?du<=R=>
 pose proof(inputs_from_fields 0 m n t d u du R HV')as HI;
 unfold inputs_bounded in HI;destruct HI as[HPositive[HStage[Hm[Hn[Ht[Hd[Hu HDu]]]]]]];
 let C:=fresh "C"in set(C:=native_cap R);
 destruct(native_cap_input R)as[HRC[HC HNativePositive]];
 fold C in HRC,HC,HNativePositive;
 assert(HC1:primitive_envelope(2^R)<=C)by(apply(native_cap_local R 1);lia);
 assert(HC2:primitive_envelope(primitive_envelope(2^R))<=C)by(apply(native_cap_local R 2);lia);
 pose proof(primitive_envelope_inflation(2^R))as HInfl;
 assert(HLinear:8*(2^R)+8<=primitive_envelope(2^R))by(unfold primitive_envelope;cbn[Nat.pow];nia);
 assert(HSquare:R*R<=C)by(pose proof(two_power_large R);unfold primitive_envelope in HC1;cbn[Nat.pow]in HC1;nia);
 unfold input_volume in HV'
 end end.
Ltac child_peak childrun :=
 match goal with HR:field_peak _<= ?R|-_=>
 let HS:=fresh "HChild"in
 assert(HS:field_peak childrun<=R)by
 (pose proof HR as HH;unfold normal_record,atomic_record,step_record in HH;
  eapply wrap_child_peak with(r:=childrun)in HH;[exact HH|cbn[In];auto 4])
 end.
Ltac output_size_bound bound :=
 let HOSize:=fresh "HOutSize"in pose proof bound as HOSize;
 unfold normal_size,atomic_size,step_size in HOSize;
 cbn[atomic_result_size]in HOSize;
 lazymatch type of HOSize with ?v<=_=>
 lazymatch goal with C:=native_cap _|-_=>
 let HB:=fresh "HOutCap"in assert(HB:v<=C)by nia
 end end.

Ltac bound_subject t :=
 lazymatch goal with C:=native_cap ?R|-_=>
 first[cbn[encodingSize Nat.add]in *;lia|
 lazymatch t with
 | @current ?m ?n ?u=>
   eapply Nat.le_trans;[apply(current_uniform m n u(primitive_envelope(2^R)));lia|assumption]
 | @subst_at nat ?m ?n ?v ?u=>
   eapply Nat.le_trans;[apply(subst_uniform m n v u(primitive_envelope(2^R)));cbn[encodingSize Nat.add]in *;lia|assumption]
 | @subst nat ?n ?v ?u=>
   change(encodingSize(@subst_at nat 0 n v u)<=C);
   eapply Nat.le_trans;[apply(subst_uniform 0 n v u(primitive_envelope(2^R)));cbn[encodingSize Nat.add]in *;lia|assumption]
 end]
 end.
Ltac native_term_fields C :=
 repeat match goal with|-context[encodingSize(qt ?t)]=>
 let HT:=fresh "HSubject"in assert(HT:encodingSize t<=C)by bound_subject t;
 bounded_field(qt t)(field_cap C)ltac:(apply qt_size;exact HT)
 end.
Ltac retain_native_sizes C R :=
 repeat match goal with
 | H:encodingSize _<=history_constructor_weight|-_=>revert H
 | H:encodingSize _<= ?j*history_frame R|-_=>revert H
 | H:encodingSize _<=replacement_budget R|-_=>revert H
 | H:_<=field_cap C|-_=>revert H
 | H:_<=point_weight|-_=>revert H
 | H:_<=binary_budget C|-_=>revert H
 | H:_<=S C*index_frame C|-_=>revert H
 | H:_<=PositiveNormalizationNativeOperationBounds.PositiveNormalizationNativeOperationBounds.substitution_budget C|-_=>revert H
 | H:_<=generation_constant*(3*C)^2|-_=>revert H
 end;
 unfold history_frame;fold C;
 clearbody C;clear - C;intros.
Ltac finish_native_size r :=
 lazymatch goal with C:=native_cap ?R|-_=>
 cbn[atomic_result_size]in *;
 rewrite apply_spine_size;cbn[terms_weight fold_right length];
 pose proof(history_constructor_bound r);
 native_term_fields C;size_fields C;size_operations C;
 repeat match goal with|-context[encodingSize(BranchingCarrier.BranchingCarrier.generation4(encode_term ?t))]=>
 let HT:=fresh "HGeneratedSubject"in assert(HT:encodingSize t<=C)by bound_subject t;
 bounded_field(BranchingCarrier.BranchingCarrier.generation4(encode_term t))
 (generation_constant*(3*C)^2)ltac:(
 pose proof(serialized_term_bound _ t);eapply Nat.le_trans;[apply generation_size|];
 replace(generation_constant*(3*C)^2)with((generation_constant*(3*C))*(3*C))by(cbn[Nat.pow];nia);
 apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l|];lia)
 end;
 retain_native_sizes C R;
 unfold normal_size,atomic_size,step_size in *;
 cbn[encodeN encodeA encodeW code_size]in *;nia
 end.

Ltac bounded_replacement HU m :=
 lazymatch type of HU with NTrace ?n ?u ?du ?c=>
 lazymatch goal with C:=native_cap ?R|-_=>
 let HCURRENT:=fresh "HCurrent"in assert(HCURRENT:encodingSize(current m u)<=C)by bound_subject(current m u);
 destruct(bounded_replacement_package _ (current m u) du c R
  (current_trace _ _ _ _ HU m) HCURRENT ltac:(unfold normal_size;lia))
 as[hc[hl[Hc[Hl[Hhc HhlSize]]]]]
 end end.

Theorem bounded_successful_workers :
 (forall d m n t u du out,subN_with reject_app d t u du=Some out ->
  forall c,NTrace n u du c ->forall R,
  field_peak(@subN_run_with 0 reject_run d m n t u du)<=R ->NBounded m n d t u du out c R) /\
 (forall d m n t u du out,subA_with reject_app d t u du=Some out ->
  forall c,NTrace n u du c ->forall R,
  field_peak(@subA_run_with 0 reject_run d m n t u du)<=R ->ABounded m n d t u du out c R) /\
 (forall d m n t u du out,subW_with reject_app d t u du=Some out ->
  forall c,NTrace n u du c ->forall R,
  field_peak(@subW_run_with 0 reject_run d m n t u du)<=R ->WBounded m n d t u du out c R).
Proof.
 apply certificates_induction.
 - intros a IH m n t u du out HO c HU R HR.
   native_setup(proj1(sub_runs_input_peak 0 reject_run)(NAtomic a)m n t u du).
   output_size_bound(normal_returned m n(NAtomic a)t u du out HO).
   cbn[subN_with]in HO;cbn[subN_run_with]in HR.
   child_peak(@subA_run_with 0 reject_run a m n t u du).
   destruct(subA_with reject_app a t u du)as[[a'|q]|]eqn:E;try discriminate;inversion HO;subst out.
   + destruct(IH m n t u du(inl a')E c HU R ltac:(assumption))as[e[h[HT[Hh HSize]]]].
     exists e;eexists;split;[now constructor|].
     eapply bounded_build with(r:=hn_atomic)(args:=[qn m;qt(current m u);qN du;pt c;
      qt t;qA a;qt(t ◁ᵢ u);qA a';pt e;h]).
     * Time fill_spine.
     * Time finish_result.
     * Time finish_native_size hn_atomic.
   + destruct(IH m n t u du(inr q)E c HU R ltac:(assumption))as[e[h[HT[Hh HSize]]]].
     exists e;eexists;split;[exact HT|].
     eapply bounded_build with(r:=hn_selected)(args:=[qn m;qt(current m u);qN du;pt c;
      qt t;qA a;qt(t ◁ᵢ u);qN q;pt e;h]);[native_fill_spine|finish_result|finish_native_size hn_selected].
 - intros da IHA db IHB m n t u du out HO c HU R HR.
   native_setup(proj1(sub_runs_input_peak 0 reject_run)(NLambda da db)m n t u du).
   output_size_bound(normal_returned m n(NLambda da db)t u du out HO).
   destruct t;try discriminate;cbn[subN_with]in HO;cbn[subN_run_with]in HR.
   child_peak(@subN_run_with 0 reject_run da m n t1 u du).
   child_peak(@subN_run_with 0 reject_run db(S m)n t2 u du).
   destruct(subN_with reject_app da t1 u du)as[da'|]eqn:EA;try discriminate.
   destruct(@subN_with reject_app db(S m)n t2 u du)as[db'|]eqn:EB;try discriminate.
   inversion HO;subst out.
   destruct(IHA m n t1 u du da' EA c HU R ltac:(assumption))as[ea[ha[HA[Hha HSizeA]]]].
   destruct(IHB(S m)n t2 u du db' EB c HU R ltac:(assumption))as[eb[hb[HB[Hhb HSizeB]]]].
   bounded_replacement HU m.
   exists(ea&&eb);eexists;split;[now constructor|].
   eapply keep_size;[intro Htyped;eapply normalize_At;try quoted;exact Htyped|].
   eapply bounded_build with(r:=hn_lambda)(args:=[qn m;qt(current m u);qN du;pt c;
    qn(S m);qt(current(S m)u);qt t1;qt(t1 ◁ᵢ u);qt t2;qt(t2 ◁ᵢ u);
    qN da;qN da';qN db;qN db';pt ea;pt eb;
    ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness m;
    hl;ha;hb]).
   + native_fill_spine.
   + finish_result.
   + finish_native_size hn_lambda.
 - intros w IHW q IHQ m n t u du out HO c HU R HR.
   native_setup(proj1(sub_runs_input_peak 0 reject_run)(NExpand w q)m n t u du).
   output_size_bound(normal_returned m n(NExpand w q)t u du out HO).
   cbn[subN_with]in HO;destruct(witness_target t w)as[v|]eqn:EV;try discriminate.
   pose proof(PositiveNormalizationCheckingBounds.PositiveNormalizationCheckingBounds.actual_target_bound
     _ t w v(2^R)Ht EV)as HV.
   pose proof(witness_target_costed_correct w _ t)as ETC.
   destruct(witness_target_costed t w)as[v0 charge]eqn:EC;cbn[fst]in ETC;rewrite EV in ETC;subst v0.
   cbn[subN_run_with]in HR;rewrite EC in HR.
   child_peak(@subW_run_with 0 reject_run w m n t u du).
   child_peak(@subN_run_with 0 reject_run q m n v u du).
   destruct(subW_with reject_app w t u du)as[w'|]eqn:EW;try discriminate.
   destruct(subN_with reject_app q v u du)as[q'|]eqn:EQ;try discriminate.
   inversion HO;subst out.
   destruct(IHW m n t u du w' EW c HU R ltac:(assumption))as[v'[ew[hw[EV'[HW[Hhw HSizeW]]]]]].
   rewrite EV in EV';injection EV' as <-.
   destruct(IHQ m n v u du q' EQ c HU R ltac:(assumption))as[eq[hq[HQ[Hhq HSizeQ]]]].
   exists(ew&&eq);eexists;split;[eapply TNExpand;[exact HW|exact HQ]|].
   eapply keep_size;[intro Htyped;eapply normalize_At;try quoted;exact Htyped|].
   eapply bounded_build with(r:=hn_expand)(args:=[qn m;qt(current m u);qN du;pt c;
    qt t;qW w;qt v;qN q;qt(t ◁ᵢ u);qW w';qt(v ◁ᵢ u);qN q';pt ew;pt eq;hw;hq]);
    [native_fill_spine|finish_result|finish_native_size hn_expand].
 - intros m n t u du out HO c HU R HR.
   native_setup(proj1(proj2(sub_runs_input_peak 0 reject_run))ASort m n t u du).
   output_size_bound(atomic_returned m n ASort t u du out HO).
   destruct t as[s|A B|i|A b|f x];try discriminate;inversion HO;subst out;cbn[encodingSize]in Ht.
   bounded_replacement HU m.
   exists true;eexists;split;[constructor|].
   eapply bounded_build with(r:=ha_sort)(args:=[qn m;qt(current m u);qN du;pt c;qn s;
    ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness s;hc]);
    [native_fill_spine|finish_result|finish_native_size ha_sort].
 - intros m n t u du out HO c HU R HR.
   native_setup(proj1(proj2(sub_runs_input_peak 0 reject_run))AVar m n t u du).
   output_size_bound(atomic_returned m n AVar t u du out HO).
   destruct t;try discriminate;cbn[subA_with]in HO;cbn[encodingSize]in Ht.
   destruct(cut_variable m n f)as[j|]eqn:EI;inversion HO;subst out.
   + unfold ABounded;rewrite(cut_variable_unselected m n f j u EI).
     bounded_replacement HU m.
     pose proof(fin_number_indexSize _ f)as HIndex.
     assert(HJ:fin_number j<=fin_number f).
     { rewrite(unselected_numbers m n f j EI).
       rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_index_formula;destruct(fin_number j<?m);lia. }
     change(StructuralCodes.fin_number j<=StructuralCodes.fin_number f)in HJ.
     assert(HJBound:StructuralCodes.fin_number j<=C)by(cbn[Nat.add]in *;lia).
     assert(HI:Typed ε(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness m(fin_number j))
      (ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.At
       (qn m)(qn(fin_number j))(qn(fin_number f)))).
     { unfold qn;rewrite(unselected_numbers m n f j EI).
       apply ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness_typed. }
     exists true;eexists;split;[constructor|].
     eapply bounded_build with(r:=ha_other)(args:=[qn m;qt(current m u);qN du;pt c;
      qn(fin_number f);qn(fin_number j);
      ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness m(fin_number j);hc]);
      [native_fill_spine|finish_result|finish_native_size ha_other].
   + apply cut_variable_selected in EI;subst f.
     unfold ABounded;rewrite selected_substitution,<-current_up.
     bounded_replacement HU m.
     exists c;eexists;split;[exact(current_trace _ _ _ _ HU m)|].
     eapply bounded_build with(r:=hm_selected)(args:=[qn m;qt(current m u);qN du;pt c;
      ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness m;
      BranchingCarrier.BranchingCarrier.generation4(encode_term(current m u));hc]);
      [native_fill_spine|unfold qt;cbn[encode_term var_code];rewrite division_number;finish_result|finish_native_size hm_selected].
 - intros da IHA db IHB m n t u du out HO c HU R HR.
   native_setup(proj1(proj2(sub_runs_input_peak 0 reject_run))(AProduct da db)m n t u du).
   output_size_bound(atomic_returned m n(AProduct da db)t u du out HO).
   destruct t;try discriminate;cbn[subA_with]in HO;cbn[subA_run_with]in HR.
   child_peak(@subN_run_with 0 reject_run da m n t1 u du).
   child_peak(@subN_run_with 0 reject_run db(S m)n t2 u du).
   destruct(subN_with reject_app da t1 u du)as[da'|]eqn:EA;try discriminate.
   destruct(@subN_with reject_app db(S m)n t2 u du)as[db'|]eqn:EB;try discriminate.
   inversion HO;subst out.
   destruct(IHA m n t1 u du da' EA c HU R ltac:(assumption))as[ea[ha[HA[Hha HSizeA]]]].
   destruct(IHB(S m)n t2 u du db' EB c HU R ltac:(assumption))as[eb[hb[HB[Hhb HSizeB]]]].
   bounded_replacement HU m.
   exists(ea&&eb);eexists;split;[now constructor|].
   eapply keep_size;[intro Htyped;eapply normalize_At;try quoted;exact Htyped|].
   eapply bounded_build with(r:=ha_product)(args:=[qn m;qt(current m u);qN du;pt c;
    qn(S m);qt(current(S m)u);qt t1;qt(t1 ◁ᵢ u);qt t2;qt(t2 ◁ᵢ u);
    qN da;qN da';qN db;qN db';pt ea;pt eb;
    ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness m;
    hl;ha;hb]);[native_fill_spine|finish_result|finish_native_size ha_product].
 - intros df IHF dx IHX m n t u du out HO c HU R HR.
   native_setup(proj1(proj2(sub_runs_input_peak 0 reject_run))(AApplication df dx)m n t u du).
   output_size_bound(atomic_returned m n(AApplication df dx)t u du out HO).
   destruct t;try discriminate;cbn[subA_with]in HO;cbn[encodingSize]in Ht.
   destruct(subA_with reject_app df t1 u du)as[[a|q]|]eqn:EF;try discriminate;
    destruct(subN_with reject_app dx t2 u du)as[x|]eqn:EX;try discriminate.
   inversion HO;subst out.
   cbn[subA_run_with]in HR.
   destruct(sub_runs_erasure 0 reject_run reject_app(fun _ _ _ _ _=>eq_refl))as[EN[EA EW]].
   rewrite EA,EN,EF,EX in HR.
   child_peak(@subA_run_with 0 reject_run df m n t1 u du).
   child_peak(@subN_run_with 0 reject_run dx m n t2 u du).
   destruct(IHF m n t1 u du(inl a)EF c HU R ltac:(assumption))as[ef[hf[HF[Hhf HSizeF]]]].
   destruct(IHX m n t2 u du x EX c HU R ltac:(assumption))as[ex[hx[HX[Hhx HSizeX]]]].
   exists(ef&&ex);eexists;split;[now constructor|].
   eapply keep_size;[intro Htyped;eapply normalize_At;try quoted;exact Htyped|].
   eapply bounded_build with(r:=ha_application)(args:=[qn m;qt(current m u);qN du;pt c;
    qt t1;qt(t1 ◁ᵢ u);qt t2;qt(t2 ◁ᵢ u);qA df;qA a;qN dx;qN x;
    pt ef;pt ex;hf;hx]);[native_fill_spine|finish_result|finish_native_size ha_application].
 - intros da IHA dx IHX m n t u du out HO c HU R HR.
   native_setup(proj2(proj2(sub_runs_input_peak 0 reject_run))(WBeta da dx)m n t u du).
   output_size_bound(step_returned m n(WBeta da dx)t u du out HO).
   destruct t;try discriminate;destruct t1;try discriminate;cbn[subW_with]in HO;cbn[subW_run_with]in HR.
   child_peak(@subN_run_with 0 reject_run da m n t1_1 u du).
   child_peak(@subN_run_with 0 reject_run dx m n t2 u du).
   pose proof(PositiveNormalizationCheckingBounds.PositiveNormalizationCheckingBounds.actual_target_bound
     _ (app(lam t1_1 t1_2)t2)(WBeta da dx)(subst t1_2 t2)(2^R)Ht eq_refl)as HTarget.
   destruct(subN_with reject_app da t1_1 u du)as[da'|]eqn:EA;try discriminate.
   destruct(subN_with reject_app dx t2 u du)as[dx'|]eqn:EX;try discriminate.
   inversion HO;subst out.
   destruct(IHA m n t1_1 u du da' EA c HU R ltac:(assumption))as[ea[ha[HA[Hha HSizeA]]]].
   destruct(IHX m n t2 u du dx' EX c HU R ltac:(assumption))as[ex[hx[HX[Hhx HSizeX]]]].
   bounded_replacement HU m.
   assert(ES:subst(t1_2 ◁ᵢ u)(t2 ◁ᵢ u)=(subst t1_2 t2)◁ᵢ u).
   { assert(EW:subW_with reject_app(WBeta da dx)(app(lam t1_1 t1_2)t2)u du=
      Some(WBeta da' dx'))by(cbn[subW_with];now rewrite EA,EX).
     pose proof(witness_target_sub_with reject_app(WBeta da dx)m n
      (app(lam t1_1 t1_2)t2)u du(WBeta da' dx')EW)as E.
     cbn[witness_target option_map]in E;now injection E. }
   pose proof(ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.standard_typed
     (S m)n u t1_2)as HB.
   pose proof(sub0_typed _ t2 t1_2)as HS.
   pose proof(sub0_typed _ (t2 ◁ᵢ u)(t1_2 ◁ᵢ u))as HT. fold Nat.add in ES. rewrite ES in HT.
   pose proof(ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.standard_typed
     m n u(subst t1_2 t2))as HV.
   exists(subst t1_2 t2),(ea&&ex);eexists;split;[reflexivity|];split.
   + rewrite <-ES;now constructor.
   + eapply keep_size;[intro Htyped;eapply normalize_Wat;try quoted;exact Htyped|].
     eapply bounded_build with(r:=hw_beta)(args:=[qn m;qt(current m u);qN du;pt c;
      qn(S m);qt(current(S m)u);qt t1_1;qt(t1_1 ◁ᵢ u);qt t1_2;qt(t1_2 ◁ᵢ u);
      qt t2;qt(t2 ◁ᵢ u);qN da;qN da';qN dx;qN dx';
      qt(subst t1_2 t2);qt((subst t1_2 t2)◁ᵢ u);pt ea;pt ex;
      ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness m;hl;
      ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness(S m)(current(S m)u)t1_2;
      ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness 0 t2 t1_2;
      ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness 0(t2 ◁ᵢ u)(t1_2 ◁ᵢ u);
      ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness m(current m u)(subst t1_2 t2);
      ha;hx]).
     * Time native_fill_spine.
     * Time finish_result.
     * Time finish_native_size hw_beta.
 - intros w IH m n t u du out HO c HU R HR.
   native_setup(proj2(proj2(sub_runs_input_peak 0 reject_run))(WFunction w)m n t u du).
   output_size_bound(step_returned m n(WFunction w)t u du out HO).
   destruct t;try discriminate;cbn[subW_with]in HO;cbn[subW_run_with]in HR.
   child_peak(@subW_run_with 0 reject_run w m n t1 u du).
   destruct(subW_with reject_app w t1 u du)as[w'|]eqn:EW;try discriminate;inversion HO;subst out.
   destruct(IH m n t1 u du w' EW c HU R ltac:(assumption))as[v[e[h[EV[HT[Hh HSize]]]]]].
   pose proof(PositiveNormalizationCheckingBounds.PositiveNormalizationCheckingBounds.actual_target_bound
     _ t1 w v(2^R)ltac:(cbn[encodingSize]in Ht;lia)EV)as HTarget.
   pose proof(ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.standard_typed m n u t2)as HX.
   exists(app v t2),e;eexists;split;[cbn[witness_target];now rewrite EV|];split;[now constructor|].
   eapply bounded_build with(r:=hw_function)(args:=[qn m;qt(current m u);qN du;pt c;
    qt t1;qt(t1 ◁ᵢ u);qt t2;qt(t2 ◁ᵢ u);qW w;qW w';qt v;qt(v ◁ᵢ u);pt e;
    ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness m(current m u)t2;h]);
    [native_fill_spine|finish_result|finish_native_size hw_function].
Qed.

End PositiveNormalizationSubstitutionWitnessBounds.
Print Assumptions PositiveNormalizationSubstitutionWitnessBounds.bounded_replacement_package.
Print Assumptions PositiveNormalizationSubstitutionWitnessBounds.bounded_successful_workers.
