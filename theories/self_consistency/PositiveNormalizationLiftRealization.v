(** Standard realization of joint lifting/checking, uniformly over original
    scoped terms and all ten external checking-trace clauses. The certificate
    is unchanged. The actual original renaming and rename_subst identity
    provide the beta square's raw operation witnesses. This is external
    standard realization, not a native producer from arbitrary independent
    Lift/NativeTrace inhabitants or a native resource-admission theorem. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution
  PositiveNormalizationLiftTrace PositiveNormalizationTraceAgreement
  PositiveNormalizationSerialization ResourceSourceLiftRealization
  ResourceSourceSubstitutionRealization ResourceAnalysisShift NamedBeta NamedTemplates.
Import ListNotations.
Module PositiveNormalizationLiftRealization.
Import CommonCodes Core Structural
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace
  PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationTraceAgreement.PositiveNormalizationTraceAgreement.

Definition qt {n}(t:Term nat n) := BranchingCarrier.BranchingCarrier.quote(encode_term t).
Definition qn k := BranchingCarrier.BranchingCarrier.quote(encode_nat k).
Definition qN d := BranchingCarrier.BranchingCarrier.quote
 (PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeN d).
Definition qA d := BranchingCarrier.BranchingCarrier.quote
 (PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeA d).
Definition qW d := BranchingCarrier.BranchingCarrier.quote
 (PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeW d).
Definition pt := GuardedTables.GuardedTables.point.
Definition NAt (atomic:bool) k t u d b := NamedBeta.NamedBeta.apply_spine
 (trace(if atomic then KA else KN))[k;t;u;d;b].
Definition WAt k t u d v w b := NamedBeta.NamedBeta.apply_spine(trace KW)[k;t;u;d;v;w;b].
Definition Numeric {n m} k (xi:Fin n->Fin m) := forall i,
 fin_number(xi i)=ResourceAnalysisShift.ResourceAnalysisShift.shift_index k(fin_number i).

Lemma weak_numeric n m k(xi:Fin n->Fin m) : Numeric k xi -> Numeric(S k)(weak xi).
Proof.
 intros H i. rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_index_lift.
 apply ResourceAnalysisShift.ResourceAnalysisShift.weak_numbers;exact H.
Qed.
Lemma shifted_rename n(t:Term nat n) m k(xi:Fin n->Fin m) : Numeric k xi ->
 ResourceSourceLiftRealization.ResourceSourceLiftRealization.shifted_code k t=encode_term(rename xi t).
Proof.
 intro H;pose proof(ResourceSourceLiftRealization.ResourceSourceLiftRealization.raw_shifted_code t k)as E.
 rewrite (raw_rename_encode t m(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k)xi
   (fun i=>eq_sym(H i)))in E.
 now injection E as <-.
Qed.
Lemma source_lift_typed n(t:Term nat n)m k(xi:Fin n->Fin m) : Numeric k xi ->
 Typed ε(ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness k t)
  (ResourceSourceLiftRealization.ResourceSourceLiftRealization.At(qn k)(qt t)(qt(rename xi t))).
Proof.
 intro H;unfold qn,qt;rewrite <-(shifted_rename n t m k xi H).
 apply ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness_typed.
Qed.
Lemma sub0_typed n(u:Term nat n)(b:Term nat(S n)) :
 Typed ε(ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness 0 u b)
  (ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.At(qn 0)(qt u)(qt b)(qt(subst b u))).
Proof. exact(ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.standard_typed 0 n u b). Qed.

Lemma trace_spine_sorted kind args env :
 NamedBeta.NamedBeta.NamedSpine ε(indices kind)(fun _=>None)args env ->
 Typed ε(NamedBeta.NamedBeta.apply_spine(trace kind)args)(𝓤 16).
Proof.
 intro H;eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=indices kind)(e:=fun _=>None)(F:=trace_type kind)(body:=NSort 16).
 - exact H.
 - destruct kind;apply NamedTemplates.NamedTemplates.close_evaluate.
 - reflexivity.
 - apply trace_sorted.
Qed.
Lemma NAt_sorted atomic k t u d b :
 Typed ε k BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε t BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε u BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε b GuardedTables.GuardedTables.boolean -> Typed ε(NAt atomic k t u d b)(𝓤 16).
Proof.
 intros Hk Ht Hu Hd Hb;unfold NAt;apply trace_spine_sorted with(env:=
  NamedTemplates.NamedTemplates.update
   (NamedTemplates.NamedTemplates.update
    (NamedTemplates.NamedTemplates.update
     (NamedTemplates.NamedTemplates.update
      (NamedTemplates.NamedTemplates.update(fun _=>None)0 k)1 t)2 u)3 d)4 b);
 destruct atomic;cbn[indices];repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
 [cbn[NamedTemplates.NamedTemplates.evaluate C B];rewrite ?lift_closed_zero;reflexivity
 |eassumption|]);constructor.
Qed.
Lemma WAt_sorted k t u d v w b :
 Typed ε k BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε t BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε u BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε v BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε w BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε b GuardedTables.GuardedTables.boolean -> Typed ε(WAt k t u d v w b)(𝓤 16).
Proof.
 intros Hk Ht Hu Hd Hv Hw Hb;unfold WAt;eapply trace_spine_sorted;
 cbn[indices];repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
 [cbn[NamedTemplates.NamedTemplates.evaluate C B];rewrite ?lift_closed_zero;reflexivity
 |eassumption|]);constructor.
Qed.
Lemma normalize_N atomic k t u d a b h :
 Typed ε k BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε t BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε u BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε h(NAt atomic k t u d(app(app InternalComparisonFolds.InternalComparisonFolds.conjunction(pt a))(pt b))) ->
 Typed ε h(NAt atomic k t u d(pt(a&&b))).
Proof.
 intros Hk Ht Hu Hd H;eapply tConv;[exact H| |].
 - apply NAt_sorted;auto using GuardedTables.GuardedTables.point_typed.
 - unfold NAt,NamedBeta.NamedBeta.apply_spine;apply beta_app;
    [constructor|apply InternalComparisonFolds.InternalComparisonFolds.conjunction_beta].
Qed.
Lemma normalize_W k t u d v w a b h :
 Typed ε k BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε t BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε u BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε v BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε w BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε h(WAt k t u d v w(app(app InternalComparisonFolds.InternalComparisonFolds.conjunction(pt a))(pt b))) ->
 Typed ε h(WAt k t u d v w(pt(a&&b))).
Proof.
 intros Hk Ht Hu Hd Hv Hw H;eapply tConv;[exact H| |].
 - apply WAt_sorted;auto using GuardedTables.GuardedTables.point_typed.
 - unfold WAt,NamedBeta.NamedBeta.apply_spine;apply beta_app;
    [constructor|apply InternalComparisonFolds.InternalComparisonFolds.conjunction_beta].
Qed.
Lemma build r args env R :
 NamedBeta.NamedBeta.NamedSpine ε(constructor_args r)(fun _=>None)args env ->
 NamedTemplates.NamedTemplates.evaluate
  (conclusion(NClosed(trace KN))(NClosed(trace KA))(NClosed(trace KW))r)env=Some R ->
 Typed ε(NamedBeta.NamedBeta.apply_spine(constructor r)args)R.
Proof.
 intros Hargs HR;eapply NamedBeta.NamedBeta.named_spine_application;
 [exact Hargs| |exact HR|apply constructor_typed].
 apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.

Ltac quoted := first[match goal with H:Typed ?G ?t ?A |- Typed ?G ?t ?B => exact H end|
 apply BranchingCarrier.BranchingCarrier.quote_typed|
 apply GuardedTables.GuardedTables.point_typed|
 apply ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness_typed|
 apply ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness_typed].
Ltac fill_spine := unfold constructor_args,args_from;
 repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
  [cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
    napps List.fold_left atn atw Num Succ IndexLift Lift Subst C B];rewrite ?lift_closed_zero;reflexivity
  |rewrite ?lift_closed_zero;quoted|]);constructor.
Ltac finish_result := unfold PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.conclusion;
 cbn[PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.result_indices
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.choose
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.rule_kind];
 cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
  conclusion choose rule_kind result_indices napps List.fold_left atn atw NAt WAt qt qn qN qA qW pt
  Unary Binary Atom And BranchingCarrier.BranchingCarrier.Node BranchingCarrier.BranchingCarrier.quote
  encode_term sort_code var_code pi_code lam_code app_code
  PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeN
  PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeA
  PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeW
  NamedBeta.NamedBeta.apply_spine BranchingCarrier.BranchingCarrier.PairTerm];
 rewrite ?lift_closed_zero;reflexivity.

Local Opaque PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace
 PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.constructor.

Theorem trace_lift_realization :
 (forall n t d b, NTrace n t d b -> forall m k(xi:Fin n->Fin m),Numeric k xi ->
   exists h,Typed ε h(NAt false(qn k)(qt t)(qt(rename xi t))(qN d)(pt b))) /\
 (forall n t d b, ATrace n t d b -> forall m k(xi:Fin n->Fin m),Numeric k xi ->
   exists h,Typed ε h(NAt true(qn k)(qt t)(qt(rename xi t))(qA d)(pt b))) /\
 (forall n t d v b, WTrace n t d v b -> forall m k(xi:Fin n->Fin m),Numeric k xi ->
   exists h,Typed ε h(WAt(qn k)(qt t)(qt(rename xi t))(qW d)(qt v)(qt(rename xi v))(pt b))).
Proof.
 apply traces_induction.
 - intros n t a e H IH m k xi HX;destruct(IH m k xi HX)as[h Hh].
   eexists.
   eapply build with(r:=n_atomic)
    (args:=[qn k;qt t;qt(rename xi t);qA a;pt e;h]).
   + fill_spine.
   + finish_result.
 - intros n A b da db ea eb HA IHA HB IHB m k xi HX.
   destruct(IHA m k xi HX)as[ha Hha].
   destruct(IHB(S m)(S k)(weak xi)(weak_numeric n m k xi HX))as[hb Hhb].
   eexists;eapply normalize_N;try apply BranchingCarrier.BranchingCarrier.quote_typed.
   eapply build with(r:=n_lambda)(args:=[qn k;qn(S k);qt A;qt(rename xi A);
    qt b;qt(rename(weak xi)b);qN da;qN db;pt ea;pt eb;
    ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness k;ha;hb]);
    [fill_spine|finish_result].
 - intros n t v w q ew eq HW IHW HQ IHQ m k xi HX.
   destruct(IHW m k xi HX)as[hw Hhw];destruct(IHQ m k xi HX)as[hq Hhq].
   eexists;eapply normalize_N;try apply BranchingCarrier.BranchingCarrier.quote_typed.
   eapply build with(r:=n_expand)(args:=[qn k;qt t;qt(rename xi t);qW w;
    qt v;qt(rename xi v);qN q;pt ew;pt eq;hw;hq]);[fill_spine|finish_result].
 - intros n s m k xi HX;eexists;eapply build with(r:=a_sort)
    (args:=[qn k;qn s;ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness s]);
    [fill_spine|finish_result].
 - intros n i m k xi HX.
   assert(HI:Typed ε(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k(fin_number i))
    (ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.At(qn k)(qn(fin_number i))(qn(fin_number(xi i))))).
   { unfold qn;rewrite HX;apply ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness_typed. }
   eexists;eapply build with(r:=a_variable)(args:=[qn k;qn(fin_number i);qn(fin_number(xi i));
    ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k(fin_number i)]);
    [fill_spine|finish_result].
 - intros n A B da db ea eb HA IHA HB IHB m k xi HX.
   destruct(IHA m k xi HX)as[ha Hha].
   destruct(IHB(S m)(S k)(weak xi)(weak_numeric n m k xi HX))as[hb Hhb].
   eexists;eapply normalize_N;try apply BranchingCarrier.BranchingCarrier.quote_typed.
   eapply build with(r:=a_product)(args:=[qn k;qn(S k);qt A;qt(rename xi A);
    qt B;qt(rename(weak xi)B);qN da;qN db;pt ea;pt eb;
    ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness k;ha;hb]);
    [fill_spine|finish_result].
 - intros n f u df du ef eu HF IHF HU IHU m k xi HX.
   destruct(IHF m k xi HX)as[hf Hhf];destruct(IHU m k xi HX)as[hu Hhu].
   eexists;eapply normalize_N;try apply BranchingCarrier.BranchingCarrier.quote_typed.
   eapply build with(r:=a_application)(args:=[qn k;qt f;qt(rename xi f);qt u;qt(rename xi u);
    qA df;qN du;pt ef;pt eu;hf;hu]);[fill_spine|finish_result].
 - intros n i m k xi HX.
   assert(HI:Typed ε(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k(fin_number i))
    (ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.At(qn k)(qn(fin_number i))(qn(fin_number(xi i))))).
   { unfold qn;rewrite HX;apply ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness_typed. }
   eexists;eapply build with(r:=a_sort_variable_mismatch)(args:=[qn k;qn(fin_number i);qn(fin_number(xi i));
    ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k(fin_number i)]);
    [fill_spine|finish_result].
 - intros n A b u da du ea eu HA IHA HU IHU m k xi HX.
   destruct(IHA m k xi HX)as[ha Hha];destruct(IHU m k xi HX)as[hu Hhu].
   pose proof(source_lift_typed(S n)b(S m)(S k)(weak xi)(weak_numeric n m k xi HX))as HB.
   pose proof(source_lift_typed n(subst b u)m k xi HX)as HV.
   pose proof(sub0_typed n u b)as HS.
   pose proof(sub0_typed m(rename xi u)(rename(weak xi)b))as HT.
   rewrite <-rename_subst in HT.
   eexists;eapply normalize_W;try apply BranchingCarrier.BranchingCarrier.quote_typed.
   eapply build with(r:=w_beta)(args:=[qn k;qn(S k);qt A;qt(rename xi A);qt b;qt(rename(weak xi)b);
    qt u;qt(rename xi u);qt(subst b u);qt(rename xi(subst b u));qN da;qN du;pt ea;pt eu;
    ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness k;
    ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness(S k)b;
    ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness 0 u b;
    ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness 0(rename xi u)(rename(weak xi)b);
    ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness k(subst b u);ha;hu]);
    [fill_spine|finish_result].
 - intros n f u w v e HW IHW m k xi HX.
   destruct(IHW m k xi HX)as[hw Hhw];pose proof(source_lift_typed n u m k xi HX)as HU.
   eexists;eapply build with(r:=w_function)(args:=[qn k;qt f;qt(rename xi f);qt u;qt(rename xi u);
    qW w;qt v;qt(rename xi v);pt e;
    ResourceSourceLiftRealization.ResourceSourceLiftRealization.witness k u;hw]);
    [fill_spine|finish_result].
Qed.

Corollary ntrace_cutoff k n(t:Term nat(k+n))d b : NTrace(k+n)t d b ->
 exists h,Typed ε h(NAt false(qn k)(qt t)
   (qt(ResourceAnalysisShift.ResourceAnalysisShift.shift_term k n t))(qN d)(pt b)).
Proof.
 intro H;apply(proj1 trace_lift_realization _ _ _ _ H (S k+n)k(@Context.wr k n)).
 intro i;apply ResourceAnalysisShift.ResourceAnalysisShift.wr_numbers.
Qed.
End PositiveNormalizationLiftRealization.
Print Assumptions PositiveNormalizationLiftRealization.shifted_rename.
Print Assumptions PositiveNormalizationLiftRealization.trace_lift_realization.
Print Assumptions PositiveNormalizationLiftRealization.ntrace_cutoff.
