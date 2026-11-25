(** Uniform external standard realization of successful stage-zero workers.
    Native history witnesses and their actual Boolean answers are constructed
    together with external checking traces at the literal returned certificate.
    No target checking trace or raw substitution square is assumed. This is
    pointwise existence of closed original-PTS witnesses, not native history
    production or internally justified resource admission. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution PositiveNormalizationSubstitutionHistory
  PositiveNormalizationNativeSubstitution PositiveNormalizationLiftRealization
  PositiveNormalizationLiftEndpoints PositiveNormalizationTraceAgreement
  ResourceSourceSubstitutionRealization NamedBeta NamedTemplates.
Import ListNotations.
Local Infix "◁ᵢ" := (subst_at) (at level 45, left associativity).

Module PositiveNormalizationSubstitutionRealization.
Import CommonCodes Core Structural
 PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationStratified.PositiveNormalizationStratified
 PositiveNormalizationTraceAgreement.PositiveNormalizationTraceAgreement
 PositiveNormalizationSubstitutionHistory.PositiveNormalizationSubstitutionHistory
 PositiveNormalizationLiftRealization.PositiveNormalizationLiftRealization
 PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.

Definition current m {n}(u:Term nat n) :=
 ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term m u.

Theorem traces_rename :
 (forall n t d b,NTrace n t d b -> forall m(xi:Fin n->Fin m),
   NTrace m(rename xi t)d b) /\
 (forall n t d b,ATrace n t d b -> forall m(xi:Fin n->Fin m),
   ATrace m(rename xi t)d b) /\
 (forall n t d v b,WTrace n t d v b -> forall m(xi:Fin n->Fin m),
   WTrace m(rename xi t)d(rename xi v)b).
Proof.
 apply traces_induction;intros;cbn[rename].
 - constructor;auto.
 - constructor;auto.
 - eapply TNExpand;[eauto|eauto].
 - constructor.
 - constructor.
 - constructor;auto.
 - constructor;auto.
 - constructor.
 - rewrite rename_subst;constructor;auto.
 - constructor;auto.
Qed.
Lemma current_trace n(u:Term nat n)du c : NTrace n u du c ->
 forall m,NTrace(m+n)(current m u)du c.
Proof.
 intros H m;induction m;[exact H|].
 cbn[current ResourceSubstitutionTransform.ResourceSubstitutionTransform.lift_term].
 exact(proj1 traces_rename _ _ _ _ IHm _ fsucc).
Qed.
Lemma current_up m n(u:Term nat n) : current m u=rename(@up m n)u.
Proof.
 induction m;[symmetry;apply rename_id|].
 change (shift(current m u)=rename(@up(S m)n)u).
 rewrite IHm;apply shift_up.
Qed.
Lemma division_number m n : fin_number(@division m n)=m.
Proof. induction m;cbn[division fin_number];auto. Qed.
Lemma unselected_numbers m n(i:Fin(S m+n))j : cut_variable m n i=Some j ->
 fin_number i=ResourceAnalysisShift.ResourceAnalysisShift.shift_index m(fin_number j).
Proof.
 revert i j;induction m;intros i j;
 dependent elimination i as[fzero|fsucc i];cbn[cut_variable fin_match];intro H;try discriminate.
 - inversion H;reflexivity.
 - inversion H;reflexivity.
 - change (option_map fsucc(cut_variable m n i)=Some j)in H.
   destruct(cut_variable m n i)as[k|]eqn:E;cbn[option_map]in H;try discriminate.
   injection H as <-;cbn[fin_number ResourceAnalysisShift.ResourceAnalysisShift.shift_index].
   now rewrite(IHm i k E).
Qed.

Definition native_check t d c := NamedBeta.NamedBeta.apply_spine
 (PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN)[t;d;c].
Lemma replacement_package n(u:Term nat n)du c : NTrace n u du c ->
 exists hc hl,
 Typed ε hc(native_check(qt u)(qN du)(pt c)) /\
 Typed ε hl(PositiveNormalizationLiftRealization.PositiveNormalizationLiftRealization.NAt
  false(qn 0)(qt u)(qt(shift u))(qN du)(pt c)).
Proof.
 intro H.
 destruct(proj1 trace_lift_realization _ _ _ _ H (S n)0 fsucc
  (fun i=>eq_refl))as[hl Hhl].
 exists(NamedBeta.NamedBeta.apply_spine
  (PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint false
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN)
  [qn 0;qt u;qt(shift u);qN du;pt c;hl]),hl.
 split;[|exact Hhl].
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.inputs
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN)(e:=fun _=>None)
  (F:=PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint_type false
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN)
  (body:=napps(NClosed(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace
    PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.KN))[NVar 1;NVar 3;NVar 4]).
 - unfold PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.inputs,
    PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.indices;
   repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
    [cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps fold_left
      PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.C
      PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.B];
     rewrite ?lift_closed_zero;reflexivity|
     rewrite ?lift_closed_zero;first[exact Hhl|apply BranchingCarrier.BranchingCarrier.quote_typed|
      apply GuardedTables.GuardedTables.point_typed]|]);constructor.
 - apply NamedTemplates.NamedTemplates.close_evaluate.
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps fold_left
    native_check NamedBeta.NamedBeta.apply_spine];rewrite ?lift_closed_zero;reflexivity.
 - apply PositiveNormalizationLiftEndpoints.PositiveNormalizationLiftEndpoints.endpoint_typed.
Qed.

Inductive normal_kind := NK | AK | MK.
Definition native_kind k := match k with NK=>HN|AK=>HA|MK=>HM end.
Definition At k rk u du c t d t' d' e := NamedBeta.NamedBeta.apply_spine
 (history(native_kind k))[rk;u;du;c;t;d;t';d';e].
Definition Wat rk u du c t d t' d' e v v' := NamedBeta.NamedBeta.apply_spine
 (history HW)[rk;u;du;c;t;d;t';d';e;v;v'].

Lemma history_spine_sorted k args env :
 NamedBeta.NamedBeta.NamedSpine ε(indices k)(fun _=>None)args env ->
 Typed ε(NamedBeta.NamedBeta.apply_spine(history k)args)(𝓤 18).
Proof.
 intro H;eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=indices k)(e:=fun _=>None)(F:=history_type k)(body:=NSort 18).
 - exact H.
 - destruct k;apply NamedTemplates.NamedTemplates.close_evaluate.
 - reflexivity.
 - apply history_sorted.
Qed.
Lemma At_sorted k rk u du c t d t' d' e :
 Typed ε rk BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε u BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε du BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε c GuardedTables.GuardedTables.boolean ->
 Typed ε t BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε t' BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d' BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε e GuardedTables.GuardedTables.boolean ->
 Typed ε(At k rk u du c t d t' d' e)(𝓤 18).
Proof.
 intros Hr Hu Hd Hc Ht HD Ht' HD' He;unfold At;eapply history_spine_sorted;
 destruct k;cbn[native_kind indices];
 repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
 [cbn[NamedTemplates.NamedTemplates.evaluate
   PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.C
   PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.B];
  rewrite ?lift_closed_zero;reflexivity|eassumption|]);constructor.
Qed.
Lemma Wat_sorted rk u du c t d t' d' e v v' :
 Typed ε rk BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε u BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε du BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε c GuardedTables.GuardedTables.boolean ->
 Typed ε t BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε t' BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d' BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε e GuardedTables.GuardedTables.boolean ->
 Typed ε v BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε v' BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε(Wat rk u du c t d t' d' e v v')(𝓤 18).
Proof.
 intros Hr Hu Hd Hc Ht HD Ht' HD' He Hv Hv';unfold Wat;eapply history_spine_sorted;
 cbn[indices];repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
 [cbn[NamedTemplates.NamedTemplates.evaluate
   PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.C
   PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.B];
  rewrite ?lift_closed_zero;reflexivity|eassumption|]);constructor.
Qed.

Lemma build r args env R :
 NamedBeta.NamedBeta.NamedSpine ε(constructor_args r)(fun _=>None)args env ->
 NamedTemplates.NamedTemplates.evaluate
  (conclusion(family_template lift_family HN)(family_template lift_family HA)
    (family_template lift_family HM)(family_template lift_family HW)r)env=Some R ->
 Typed ε(NamedBeta.NamedBeta.apply_spine(constructor r)args)R.
Proof.
 intros Hargs HR;eapply NamedBeta.NamedBeta.named_spine_application;
 [exact Hargs| |exact HR|apply constructor_typed].
 apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.

Lemma normalize_At k rk u du c t d t' d' a b h :
 Typed ε rk BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε u BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε du BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε c GuardedTables.GuardedTables.boolean ->
 Typed ε t BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε t' BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d' BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε h(At k rk u du c t d t' d'
  (app(app InternalComparisonFolds.InternalComparisonFolds.conjunction(pt a))(pt b))) ->
 Typed ε h(At k rk u du c t d t' d'(pt(a&&b))).
Proof.
 intros Hr Hu Hd Hc Ht HD Ht' HD' H;eapply tConv;[exact H| |].
 - apply At_sorted;auto using GuardedTables.GuardedTables.point_typed.
 - unfold At,NamedBeta.NamedBeta.apply_spine;apply beta_app;
   [constructor|apply InternalComparisonFolds.InternalComparisonFolds.conjunction_beta].
Qed.
Lemma normalize_Wat rk u du c t d t' d' a b v v' h :
 Typed ε rk BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε u BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε du BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε c GuardedTables.GuardedTables.boolean ->
 Typed ε t BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε t' BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε d' BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε v BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε v' BranchingCarrier.BranchingCarrier.carrier ->
 Typed ε h(Wat rk u du c t d t' d'
  (app(app InternalComparisonFolds.InternalComparisonFolds.conjunction(pt a))(pt b))v v') ->
 Typed ε h(Wat rk u du c t d t' d'(pt(a&&b))v v').
Proof.
 intros Hr Hu Hd Hc Ht HD Ht' HD' Hv Hv' H;eapply tConv;[exact H| |].
 - apply Wat_sorted;auto using GuardedTables.GuardedTables.point_typed.
 - unfold Wat,NamedBeta.NamedBeta.apply_spine;apply beta_app;[|constructor].
   apply beta_app;[|constructor]. apply beta_app;
   [constructor|apply InternalComparisonFolds.InternalComparisonFolds.conjunction_beta].
Qed.

Lemma evaluate_family k (e:NamedTemplates.NamedTemplates.environment 0) :
 NamedTemplates.NamedTemplates.evaluate(family_template lift_family k)e=Some(history k).
Proof.
 unfold history;rewrite <-(@lift_closed_zero(close(family_template lift_family k)_)).
 apply NamedTemplates.NamedTemplates.evaluate_close.
Qed.
Lemma evaluate_private_family k (e:NamedTemplates.NamedTemplates.environment 0) :
 NamedTemplates.NamedTemplates.evaluate
  (family_template_with_families lift_family normal_family k)e=Some(history k).
Proof. apply evaluate_family. Qed.
Local Opaque family_template family_template_with_families history constructor.

Ltac quoted := rewrite ?lift_closed_zero;
 first[match goal with H:Typed ?G ?t ?A|-Typed ?G ?t ?B=>exact H end|
 apply BranchingCarrier.BranchingCarrier.quote_typed|
 apply GuardedTables.GuardedTables.point_typed|
 apply BranchingCarrier.BranchingCarrier.generation4_typed|
 apply ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness_typed|
 apply ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness_typed].
Ltac field_value :=
 cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
  napps fold_left atn atw Num Succ IndexLift Subst lift_family normal_family
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.C
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.B
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.N
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Atom
  BranchingCarrier.BranchingCarrier.G];
 rewrite ?evaluate_family,?evaluate_private_family,?lift_closed_zero;reflexivity.
Ltac fill_spine := unfold constructor_args,constructor_args_with,
 constructor_args_with_families,args_with_families,common;
 repeat(eapply NamedBeta.NamedBeta.named_spine_cons;[field_value|quoted|]);constructor.
Ltac finish_result :=
 cbn[conclusion choose rule_kind result_indices result_tail napps fold_left map
  NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update];
 rewrite ?evaluate_family,?evaluate_private_family;
 cbn[At Wat native_kind NamedBeta.NamedBeta.apply_spine qt qn qN qA qW pt
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Unary
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Binary
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.Atom
  PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.And
  BranchingCarrier.BranchingCarrier.Node BranchingCarrier.BranchingCarrier.quote
  BranchingCarrier.BranchingCarrier.PairTerm
  NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps fold_left
  encode_term sort_code var_code pi_code lam_code app_code
  PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeN
  PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeA
  PositiveNormalizationSerialization.PositiveNormalizationSerialization.encodeW];
 rewrite ?lift_closed_zero;reflexivity.

Definition NRealized m n d(t:Term nat(S m+n))(u:Term nat n)du out c :=
 exists e h,NTrace(m+n)(t ◁ᵢ u)out e /\
 Typed ε h(At NK(qn m)(qt(current m u))(qN du)(pt c)
  (qt t)(qN d)(qt(t ◁ᵢ u))(qN out)(pt e)).
Definition ARealized m n d(t:Term nat(S m+n))(u:Term nat n)du out c :=
 match out with
 |inl a=>exists e h,ATrace(m+n)(t ◁ᵢ u)a e /\
  Typed ε h(At AK(qn m)(qt(current m u))(qN du)(pt c)
   (qt t)(qA d)(qt(t ◁ᵢ u))(qA a)(pt e))
 |inr q=>exists e h,NTrace(m+n)(t ◁ᵢ u)q e /\
  Typed ε h(At MK(qn m)(qt(current m u))(qN du)(pt c)
   (qt t)(qA d)(qt(t ◁ᵢ u))(qN q)(pt e)) end.
Definition WRealized m n w(t:Term nat(S m+n))(u:Term nat n)du out c :=
 exists v e h,witness_target t w=Some v /\
 WTrace(m+n)(t ◁ᵢ u)out(v ◁ᵢ u)e /\
 Typed ε h(Wat(qn m)(qt(current m u))(qN du)(pt c)
  (qt t)(qW w)(qt(t ◁ᵢ u))(qW out)(pt e)(qt v)(qt(v ◁ᵢ u))).

Theorem successful_workers_realized :
 (forall d m n t u du out,subN_with reject_app d t u du=Some out ->
  forall c,NTrace n u du c ->NRealized m n d t u du out c) /\
 (forall d m n t u du out,subA_with reject_app d t u du=Some out ->
  forall c,NTrace n u du c ->ARealized m n d t u du out c) /\
 (forall d m n t u du out,subW_with reject_app d t u du=Some out ->
  forall c,NTrace n u du c ->WRealized m n d t u du out c).
Proof.
 apply certificates_induction.
 - intros a IH m n t u du out HO c HU;cbn[subN_with]in HO.
   destruct(subA_with reject_app a t u du)as[[a'|q]|]eqn:E;try discriminate;
    inversion HO;subst out.
   + destruct(IH m n t u du(inl a')E c HU)as[e[h[HT Hh]]].
     exists e; eexists;split;[now constructor|].
     eapply build with(r:=hn_atomic)(args:=[qn m;qt(current m u);qN du;pt c;
      qt t;qA a;qt(t ◁ᵢ u);qA a';pt e;h]);[fill_spine|finish_result].
   + destruct(IH m n t u du(inr q)E c HU)as[e[h[HT Hh]]].
     exists e; eexists;split;[exact HT|].
     eapply build with(r:=hn_selected)(args:=[qn m;qt(current m u);qN du;pt c;
      qt t;qA a;qt(t ◁ᵢ u);qN q;pt e;h]);[fill_spine|finish_result].
 - intros da IHA db IHB m n t u du out HO c HU;destruct t;try discriminate.
   cbn[subN_with]in HO.
   destruct(subN_with reject_app da t1 u du)as[da'|]eqn:EA;try discriminate.
   destruct(@subN_with reject_app db(S m)n t2 u du)as[db'|]eqn:EB;try discriminate.
   inversion HO;subst out.
   destruct(IHA m n t1 u du da' EA c HU)as[ea[ha[HA Hha]]].
   destruct(IHB(S m)n t2 u du db' EB c HU)as[eb[hb[HB Hhb]]].
   destruct(replacement_package _ _ _ _(current_trace _ _ _ _ HU m))as[hc[hl[Hc Hl]]].
   exists(ea&&eb);eexists;split;[now constructor|].
   eapply normalize_At;try quoted.
   eapply build with(r:=hn_lambda)(args:=[qn m;qt(current m u);qN du;pt c;
    qn(S m);qt(current(S m)u);qt t1;qt(t1 ◁ᵢ u);qt t2;qt(t2 ◁ᵢ u);
    qN da;qN da';qN db;qN db';pt ea;pt eb;
    ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness m;
    hl;ha;hb]);[fill_spine|finish_result].
 - intros w IHW q IHQ m n t u du out HO c HU;cbn[subN_with]in HO.
   destruct(witness_target t w)as[v|]eqn:EV;try discriminate.
   destruct(subW_with reject_app w t u du)as[w'|]eqn:EW;try discriminate.
   destruct(subN_with reject_app q v u du)as[q'|]eqn:EQ;try discriminate.
   inversion HO;subst out.
   destruct(IHW m n t u du w' EW c HU)as[v'[ew[hw[EV'[HW Hhw]]]]].
   rewrite EV in EV';injection EV' as <-.
   destruct(IHQ m n v u du q' EQ c HU)as[eq[hq[HQ Hhq]]].
   exists(ew&&eq);eexists;split;[eapply TNExpand;[exact HW|exact HQ]|].
   eapply normalize_At;try quoted.
   eapply build with(r:=hn_expand)(args:=[qn m;qt(current m u);qN du;pt c;
    qt t;qW w;qt v;qN q;qt(t ◁ᵢ u);qW w';qt(v ◁ᵢ u);qN q';pt ew;pt eq;hw;hq]);
    [fill_spine|finish_result].
 - intros m n t u du out HO c HU;
   destruct t as[s|A B|i|A b|f x];try discriminate;inversion HO;subst out.
   destruct(replacement_package _ _ _ _(current_trace _ _ _ _ HU m))as[hc[hl[Hc Hl]]].
   exists true;eexists;split;[constructor|].
   eapply build with(r:=ha_sort)(args:=[qn m;qt(current m u);qN du;pt c;qn s;
    ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness s;hc]);
    [fill_spine|finish_result].
 - intros m n t u du out HO c HU;destruct t;try discriminate;cbn[subA_with]in HO.
   destruct(cut_variable m n f)as[j|]eqn:EI;inversion HO;subst out.
   + unfold ARealized;rewrite(cut_variable_unselected m n f j u EI).
     destruct(replacement_package _ _ _ _(current_trace _ _ _ _ HU m))as[hc[hl[Hc Hl]]].
     assert(HI:Typed ε(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness m(fin_number j))
      (ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.At
       (qn m)(qn(fin_number j))(qn(fin_number f)))).
     { unfold qn;rewrite(unselected_numbers m n f j EI).
       apply ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness_typed. }
     exists true;eexists;split;[constructor|].
     eapply build with(r:=ha_other)(args:=[qn m;qt(current m u);qN du;pt c;
      qn(fin_number f);qn(fin_number j);
      ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness m(fin_number j);hc]);
      [fill_spine|finish_result].
   + apply cut_variable_selected in EI;subst f.
     unfold ARealized;rewrite selected_substitution,<-current_up.
     destruct(replacement_package _ _ _ _(current_trace _ _ _ _ HU m))as[hc[hl[Hc Hl]]].
     exists c;eexists;split;[exact(current_trace _ _ _ _ HU m)|].
     eapply build with(r:=hm_selected)(args:=[qn m;qt(current m u);qN du;pt c;
      ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_witness m;
      BranchingCarrier.BranchingCarrier.generation4(encode_term(current m u));hc]);
      [fill_spine|unfold qt;cbn[encode_term var_code];rewrite division_number;finish_result].
 - intros da IHA db IHB m n t u du out HO c HU;destruct t;try discriminate.
   cbn[subA_with]in HO.
   destruct(subN_with reject_app da t1 u du)as[da'|]eqn:EA;try discriminate.
   destruct(@subN_with reject_app db(S m)n t2 u du)as[db'|]eqn:EB;try discriminate.
   inversion HO;subst out.
   destruct(IHA m n t1 u du da' EA c HU)as[ea[ha[HA Hha]]].
   destruct(IHB(S m)n t2 u du db' EB c HU)as[eb[hb[HB Hhb]]].
   destruct(replacement_package _ _ _ _(current_trace _ _ _ _ HU m))as[hc[hl[Hc Hl]]].
   exists(ea&&eb);eexists;split;[now constructor|].
   eapply normalize_At;try quoted.
   eapply build with(r:=ha_product)(args:=[qn m;qt(current m u);qN du;pt c;
    qn(S m);qt(current(S m)u);qt t1;qt(t1 ◁ᵢ u);qt t2;qt(t2 ◁ᵢ u);
    qN da;qN da';qN db;qN db';pt ea;pt eb;
    ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness m;
    hl;ha;hb]);[fill_spine|finish_result].
 - intros df IHF dx IHX m n t u du out HO c HU;destruct t;try discriminate.
   cbn[subA_with]in HO.
   destruct(subA_with reject_app df t1 u du)as[[a|q]|]eqn:EF;try discriminate;
    destruct(subN_with reject_app dx t2 u du)as[x|]eqn:EX;try discriminate.
   inversion HO;subst out.
   destruct(IHF m n t1 u du(inl a)EF c HU)as[ef[hf[HF Hhf]]].
   destruct(IHX m n t2 u du x EX c HU)as[ex[hx[HX Hhx]]].
   exists(ef&&ex);eexists;split;[now constructor|].
   eapply normalize_At;try quoted.
   eapply build with(r:=ha_application)(args:=[qn m;qt(current m u);qN du;pt c;
    qt t1;qt(t1 ◁ᵢ u);qt t2;qt(t2 ◁ᵢ u);qA df;qA a;qN dx;qN x;
    pt ef;pt ex;hf;hx]);[fill_spine|finish_result].
 - intros da IHA dx IHX m n t u du out HO c HU;destruct t;try discriminate.
   destruct t1;try discriminate;cbn[subW_with]in HO.
   destruct(subN_with reject_app da t1_1 u du)as[da'|]eqn:EA;try discriminate.
   destruct(subN_with reject_app dx t2 u du)as[dx'|]eqn:EX;try discriminate.
   inversion HO;subst out.
   destruct(IHA m n t1_1 u du da' EA c HU)as[ea[ha[HA Hha]]].
   destruct(IHX m n t2 u du dx' EX c HU)as[ex[hx[HX Hhx]]].
   destruct(replacement_package _ _ _ _(current_trace _ _ _ _ HU m))as[hc[hl[Hc Hl]]].
   assert(ES:subst(t1_2 ◁ᵢ u)(t2 ◁ᵢ u)=(subst t1_2 t2)◁ᵢ u).
   { assert(EW:subW_with reject_app(WBeta da dx)(app(lam t1_1 t1_2)t2)u du=
      Some(WBeta da' dx')) by(cbn[subW_with];now rewrite EA,EX).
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
   + eapply normalize_Wat;try quoted.
     eapply build with(r:=hw_beta)(args:=[qn m;qt(current m u);qN du;pt c;
      qn(S m);qt(current(S m)u);qt t1_1;qt(t1_1 ◁ᵢ u);qt t1_2;qt(t1_2 ◁ᵢ u);
      qt t2;qt(t2 ◁ᵢ u);qN da;qN da';qN dx;qN dx';
      qt(subst t1_2 t2);qt((subst t1_2 t2)◁ᵢ u);pt ea;pt ex;
      ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.natural_successor_witness m;hl;
      ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness(S m)(current(S m)u)t1_2;
      ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness 0 t2 t1_2;
      ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness 0(t2 ◁ᵢ u)(t1_2 ◁ᵢ u);
      ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness m(current m u)(subst t1_2 t2);
      ha;hx]);[fill_spine|finish_result].
 - intros w IH m n t u du out HO c HU;destruct t;try discriminate;cbn[subW_with]in HO.
   destruct(subW_with reject_app w t1 u du)as[w'|]eqn:EW;try discriminate.
   inversion HO;subst out.
   destruct(IH m n t1 u du w' EW c HU)as[v[e[h[EV[HT Hh]]]]].
   pose proof(ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.standard_typed
    m n u t2)as HX.
   exists(app v t2),e;eexists;split;[cbn[witness_target];now rewrite EV|];split;[now constructor|].
   eapply build with(r:=hw_function)(args:=[qn m;qt(current m u);qN du;pt c;
    qt t1;qt(t1 ◁ᵢ u);qt t2;qt(t2 ◁ᵢ u);qW w;qW w';qt v;qt(v ◁ᵢ u);pt e;
    ResourceSourceSubstitutionRealization.ResourceSourceSubstitutionRealization.witness m(current m u)t2;h]);
    [fill_spine|finish_result].
Qed.

Theorem successful_history_realized m n d t u du out c :
 NH m n d t u du(Some out) ->NTrace n u du c ->NRealized m n d t u du out c.
Proof.
 intros H HU;eapply(proj1 successful_workers_realized);[apply histories_sound;exact H|exact HU].
Qed.
Theorem successful_atomic_history_realized m n d t u du out c :
 AH m n d t u du(Some out) ->NTrace n u du c ->ARealized m n d t u du out c.
Proof.
 intros H HU;eapply(proj1(proj2 successful_workers_realized));
 [apply histories_sound;exact H|exact HU].
Qed.
Theorem successful_step_history_realized m n d t u du out c :
 WH m n d t u du(Some out) ->NTrace n u du c ->WRealized m n d t u du out c.
Proof.
 intros H HU;eapply(proj2(proj2 successful_workers_realized));
 [apply histories_sound;exact H|exact HU].
Qed.

(** Accepted replacement data supplies the independent leaf traces. The
    actual output answer is then true, rather than an additional premise. *)
Theorem substitute_zero_realized m n d t u du out :
 substitute_at 0 m n d t u du=Some out ->checkN u du=true ->
 exists h,Typed ε h(At NK(qn m)(qt(current m u))(qN du)(pt true)
  (qt t)(qN d)(qt(t ◁ᵢ u))(qN out)(pt true)).
Proof.
 intros HO HU.
 assert(HH:NH m n d t u du(Some out)) by(now apply nh_iff).
 destruct(successful_history_realized m n d t u du out true HH
  (proj1 accepted_trace_complete du n u HU))as[e[h[HT Hh]]].
 pose proof(ntrace_agreement _ _ _ _ HT)as E.
 pose proof(ntrace_agreement _ _ _ _ (successful_nh_trace _ _ _ _ _ _ _ HH HU))as ET.
 rewrite ET in E;subst e;now exists h.
Qed.
End PositiveNormalizationSubstitutionRealization.
Print Assumptions PositiveNormalizationSubstitutionRealization.traces_rename.
Print Assumptions PositiveNormalizationSubstitutionRealization.successful_workers_realized.
Print Assumptions PositiveNormalizationSubstitutionRealization.successful_history_realized.
Print Assumptions PositiveNormalizationSubstitutionRealization.substitute_zero_realized.
