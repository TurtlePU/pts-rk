(** Joint positive substitution/application histories. The selected application
    branch invokes the actual application family in the SAME positive fold.
    All fifteen clauses contain input data, independent source-operation
    guards and recursive histories, never the current output checking/truth.
    This removes the stage-zero restriction on native safety. Constructing
    these histories from accepted original sources remains a separate theorem. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationNativeTrace
 PositiveNormalizationNativeSubstitution SortedLambdaCheck NamedDependentInstantiation.
Import ListNotations.
Module PositiveNormalizationJointSignature.
Import CommonCodes Core PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.

Inductive kind := substitution (k:PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.kind) | application.
Definition indices k := match k with
 |substitution k=>PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.indices k
 |application=>[(0,C);(1,C);(2,B);(3,C);(4,C);(5,B);(6,C);(7,B)] end.
Definition predicate k:=npis(indices k)(NSort 4).
Definition predicate_name k:=match k with substitution k=>PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.predicate_name k|application=>1004 end.
Definition choose pn pa pm pw pp k:=match k with
 |substitution k=>PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.choose pn pa pm pw k|application=>pp end.
Definition ap p f df bf u du bu d e:=napps p[f;df;bf;u;du;bu;d;e].
Inductive rule:=base(r:PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.rule)|selected_application|apply_atomic|apply_lambda|apply_expand.
Definition rules:=map base PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.rules++[selected_application;apply_atomic;apply_lambda;apply_expand].
Definition rule_kind r:=match r with
 |base r=>substitution(PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.rule_kind r)|selected_application=>substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HM
 |_=>application end.
Definition method r:=match r with base r=>PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.method r|selected_application=>1021
 |apply_atomic=>1022|apply_lambda=>1023|apply_expand=>1024 end.
Definition args_with_all lift normal atomic weak pn pa pm pw pp r:=match r with
 |base r=>PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.args_with_families lift normal pn pa pm pw r
 |selected_application=>PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.common++
  [(24,C);(25,C);(26,C);(27,C);(28,C);(29,C);(30,C);(31,C);(32,B);(33,B);(34,C);(35,B);
   (60,PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.atn pm(NVar 20)(NVar 21)(NVar 22)(NVar 23)
     (NVar 24)(NVar 28)(NVar 25)(NVar 29)(NVar 32));
   (61,PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.atn pn(NVar 20)(NVar 21)(NVar 22)(NVar 23)
     (NVar 26)(NVar 30)(NVar 27)(NVar 31)(NVar 33));
   (62,ap pp(NVar 25)(NVar 29)(NVar 32)(NVar 27)(NVar 31)(NVar 33)(NVar 34)(NVar 35))]
 |apply_atomic=>[(20,C);(21,C);(22,B);(23,C);(24,C);(25,B);
   (50,napps atomic[NVar 20;NVar 21;NVar 22]);
   (51,napps normal[NVar 23;NVar 24;NVar 25])]
 |apply_lambda=>[(20,C);(21,C);(22,C);(23,C);(24,C);(25,C);(26,C);(27,C);(28,B);(29,B);(30,B);
   (50,PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.Subst(Atom NZero)(NVar 22)(NVar 21)(NVar 23));
   (51,napps normal[NVar 20;NVar 24;NVar 28]);
   (52,napps normal[NVar 22;NVar 26;NVar 29]);
   (60,PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.atn pn(Atom NZero)(NVar 22)(NVar 26)(NVar 29)
      (NVar 21)(NVar 25)(NVar 23)(NVar 27)(NVar 30))]
 |apply_expand=>[(20,C);(21,C);(22,C);(23,C);(24,C);(25,C);(26,C);(27,B);(28,B);(29,B);(30,B);
   (50,napps weak[NVar 20;NVar 23;NVar 21;NVar 27]);
   (60,ap pp(NVar 21)(NVar 24)(NVar 28)(NVar 22)(NVar 25)(NVar 29)(NVar 26)(NVar 30))]
 end.
Definition atomic_type:=trace_type KA.
Definition atomic_value:=trace KA.
Definition atomic_family:=NClosed atomic_value.
Definition weak_type:=trace_type KW.
Definition weak_value:=trace KW.
Definition weak_family:=NClosed weak_value.
Definition args_with_families lift normal:=args_with_all lift normal atomic_family weak_family.
Definition normal_type:=PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.normal_type.
Definition normal_value:=PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.normal_value.
Definition normal_family:=NClosed normal_value.
Definition lift_type:=PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.lift_type.
Definition lift_value:=PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.lift_value.
Definition lift_family:=NClosed lift_value.
Definition args_with lift:=args_with_families lift normal_family.
Definition args_from:=args_with lift_family.
Definition result_indices r:=match r with
 |base r=>PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.result_indices r
 |selected_application=>map NVar[20;21;22;23]++
   [Binary TApp(NVar 24)(NVar 26);Binary TApp(NVar 28)(NVar 30);
    Binary TApp(NVar 25)(NVar 27);NVar 34;NVar 35]
 |apply_atomic=>[NVar 20;Unary CVar(NVar 21);NVar 22;NVar 23;NVar 24;NVar 25;
    Unary CVar(Binary TApp(NVar 21)(NVar 24));And(NVar 22)(NVar 25)]
 |apply_lambda=>[Binary TLam(NVar 20)(NVar 21);Binary CAbstraction(NVar 24)(NVar 25);
    And(NVar 28)GuardedTables.GuardedTables.T;NVar 22;NVar 26;NVar 29;
    Binary CConversion(Binary SContract(NVar 24)(NVar 26))(NVar 27);
    And(And(NVar 28)(NVar 29))(NVar 30)]
 |apply_expand=>[NVar 20;Binary CConversion(NVar 23)(NVar 24);And(NVar 27)(NVar 28);
    NVar 22;NVar 25;NVar 29;Binary CConversion(Unary SAppLeft(NVar 23))(NVar 26);
    And(NVar 27)(NVar 30)] end.
Definition conclusion pn pa pm pw pp r:=napps(choose pn pa pm pw pp(rule_kind r))(result_indices r).
Definition families:=[substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HN;substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HA;substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HM;substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HW;application].
Definition fields_with_all lift normal atomic weak:=map(fun k=>(predicate_name k,predicate k))families++
 map(fun r=>(method r,npis(args_with_all lift normal atomic weak(NVar 1000)(NVar 1001)(NVar 1002)(NVar 1003)(NVar 1004)r)
  (conclusion(NVar 1000)(NVar 1001)(NVar 1002)(NVar 1003)(NVar 1004)r)))rules.
Definition fields_with_families lift normal:=fields_with_all lift normal atomic_family weak_family.
Definition fields_with lift:=fields_with_families lift normal_family.
Definition fields:=fields_with lift_family.
Definition family_template_with_all lift normal atomic weak k:=nlams(indices k)(npis(fields_with_all lift normal atomic weak)
 (napps(NVar(predicate_name k))(map(fun it=>NVar(fst it))(indices k)))).
Definition family_template_with_families lift normal:=family_template_with_all lift normal atomic_family weak_family.
Definition family_template lift:=family_template_with_families lift normal_family.
Definition history_type k:=close(npis(indices k)(NSort 18))(ltac:(destruct k as[k|];try destruct k;reflexivity)).
Definition history k:=close(family_template lift_family k)(ltac:(destruct k as[k|];try destruct k;reflexivity)).
Definition use h:=napps h(map NVar[1000;1001;1002;1003;1004;1010;1011;1012;1013;1014;1015;1016;1017;1018;1019;1020;1021;1022;1023;1024]).
Definition recursive i:=match i with 60|61|62=>true|_=>false end.
Definition constructor_args_with_all lift normal atomic weak r:=args_with_all lift normal atomic weak
 (family_template_with_all lift normal atomic weak(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HN))
 (family_template_with_all lift normal atomic weak(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HA))
 (family_template_with_all lift normal atomic weak(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HM))
 (family_template_with_all lift normal atomic weak(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HW))
 (family_template_with_all lift normal atomic weak application)r.
Definition constructor_args_with_families lift normal:=constructor_args_with_all lift normal atomic_family weak_family.
Definition constructor_args_with lift:=constructor_args_with_families lift normal_family.
Definition constructor_args:=constructor_args_with lift_family.
Definition constructor_type_template_with_all lift normal atomic weak r:=npis(constructor_args_with_all lift normal atomic weak r)
 (conclusion(family_template_with_all lift normal atomic weak(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HN))
 (family_template_with_all lift normal atomic weak(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HA))
 (family_template_with_all lift normal atomic weak(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HM))
 (family_template_with_all lift normal atomic weak(substitution PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.HW))
 (family_template_with_all lift normal atomic weak application)r).
Definition constructor_type_template_with_families lift normal:=constructor_type_template_with_all lift normal atomic_family weak_family.
Definition constructor_type_template lift:=constructor_type_template_with_families lift normal_family.
Definition constructor_template_with_all lift normal atomic weak r:=nlams
 (constructor_args_with_all lift normal atomic weak r++fields_with_all lift normal atomic weak)
 (napps(NVar(method r))(map(fun it=>let i:=fst it in
 if recursive i then use(NVar i)else NVar i)(constructor_args_with_all lift normal atomic weak r))).
Definition constructor_template_with_families lift normal:=constructor_template_with_all lift normal atomic_family weak_family.
Definition constructor_template lift:=constructor_template_with_families lift normal_family.
Definition constructor_type r:=close(constructor_type_template lift_family r)(ltac:(destruct r as[r| | | |];try destruct r;reflexivity)).
Definition constructor r:=close(constructor_template lift_family r)(ltac:(destruct r as[r| | | |];try destruct r;reflexivity)).
Definition constructor_rank r:=match r with base r=>PositiveNormalizationNativeSubstitution.PositiveNormalizationNativeSubstitution.constructor_rank r|apply_atomic=>18|_=>19 end.
Definition open_term t : Term nat 1 := match assemble t[1100]with Some t=>t|None=>𝓤 0 end.
(** Inspect only assembly success; never normalize the assembled payload just
    to prove that the default branch is unused. *)
Definition open_scoped t := match assemble t[1100]with Some _=>true|None=>false end.
Lemma open_assembled t : open_scoped t=true -> assemble t[1100]=Some(open_term t).
Proof.
 unfold open_scoped,open_term;destruct(assemble t[1100]);[reflexivity|discriminate].
Qed.
Lemma fill_family_template k :
 NamedTemplates.NamedTemplates.substitute_named 1100 lift_value
  (family_template(NVar 1100)k)=family_template lift_family k.
Proof. destruct k as[k|];try destruct k;reflexivity. Qed.
Lemma fill_constructor_type_template r :
 NamedTemplates.NamedTemplates.substitute_named 1100 lift_value
  (constructor_type_template(NVar 1100)r)=constructor_type_template lift_family r.
Proof. destruct r as[r| | | |];try destruct r;reflexivity. Qed.
Lemma fill_constructor_template r :
 NamedTemplates.NamedTemplates.substitute_named 1100 lift_value
  (constructor_template(NVar 1100)r)=constructor_template lift_family r.
Proof. destruct r as[r| | | |];try destruct r;reflexivity. Qed.
Definition open2_term t : Term nat 2 := match assemble t[1101;1100]with Some t=>t|None=>𝓤 0 end.
Definition open2_scoped t := match assemble t[1101;1100]with Some _=>true|None=>false end.
Lemma open2_assembled t : open2_scoped t=true -> assemble t[1101;1100]=Some(open2_term t).
Proof.
 unfold open2_scoped,open2_term;destruct(assemble t[1101;1100]);[reflexivity|discriminate].
Qed.
Lemma fill_normal_family_template k :
 NamedTemplates.NamedTemplates.substitute_named 1101 normal_value
  (family_template_with_families(NVar 1100)(NVar 1101)k)=family_template(NVar 1100)k.
Proof. destruct k as[k|];try destruct k;reflexivity. Qed.
Lemma fill_normal_constructor_type_template r :
 NamedTemplates.NamedTemplates.substitute_named 1101 normal_value
  (constructor_type_template_with_families(NVar 1100)(NVar 1101)r)=constructor_type_template(NVar 1100)r.
Proof. destruct r as[r| | | |];try destruct r;reflexivity. Qed.
Lemma fill_normal_constructor_template r :
 NamedTemplates.NamedTemplates.substitute_named 1101 normal_value
  (constructor_template_with_families(NVar 1100)(NVar 1101)r)=constructor_template(NVar 1100)r.
Proof. destruct r as[r| | | |];try destruct r;reflexivity. Qed.
(** Keep every large closed checking family symbolic during verification. *)
Definition extra_context:=ε & lift_type & lift_closed normal_type & lift_closed atomic_type & lift_closed weak_type.
Definition open_named xs t :Term nat(length xs):=match assemble t xs with Some t=>t|None=>𝓤 0 end.
Definition scoped_named xs t:=match assemble t xs with Some _=>true|None=>false end.
Lemma open_named_assembled xs t:scoped_named xs t=true ->assemble t xs=Some(open_named xs t).
Proof. unfold scoped_named,open_named;destruct(assemble t xs);[reflexivity|discriminate]. Qed.
Definition fill_weak:=NamedTemplates.NamedTemplates.substitute_named 1103 weak_value.
Definition fill_extra t:=NamedTemplates.NamedTemplates.substitute_named 1102 atomic_value(fill_weak t).
Lemma instantiate_extra template type_template:
 scoped_named[1103;1102;1101;1100]template=true ->
 scoped_named[1103;1102;1101;1100]type_template=true ->
 scoped_named[1102;1101;1100](fill_weak template)=true ->
 scoped_named[1102;1101;1100](fill_weak type_template)=true ->
 open2_scoped(fill_extra template)=true ->open2_scoped(fill_extra type_template)=true ->
 Typed extra_context(open_named[1103;1102;1101;1100]template)
  (open_named[1103;1102;1101;1100]type_template) ->
 Typed(ε & lift_type & lift_closed normal_type)(open2_term(fill_extra template))
  (open2_term(fill_extra type_template)).
Proof.
 intros Ht HT Hwt HwT Hat HaT H.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_context
  [1101;1100](ε & lift_type & lift_closed normal_type)
  (fill_weak template)(fill_weak type_template)1102 atomic_value atomic_type
  (open_named[1102;1101;1100](fill_weak template))
  (open_named[1102;1101;1100](fill_weak type_template))).
 - now apply open_named_assembled.
 - now apply open_named_assembled.
 - now apply open2_assembled.
 - now apply open2_assembled.
 - exact(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace_sorted KA).
 - eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_context
    [1102;1101;1100](ε & lift_type & lift_closed normal_type & lift_closed atomic_type)
    template type_template 1103 weak_value weak_type
    (open_named[1103;1102;1101;1100]template)
    (open_named[1103;1102;1101;1100]type_template)).
   + now apply open_named_assembled.
   + now apply open_named_assembled.
   + now apply open_named_assembled.
   + now apply open_named_assembled.
   + exact(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace_sorted KW).
   + exact H.
Qed.
Lemma extra_context_wf:Preservation.wf extra_context.
Proof.
 unfold extra_context.
 apply(Preservation.wf_cons 4).
 - apply(Preservation.wf_cons 4).
   + apply(Preservation.wf_cons 4).
     * apply(Preservation.wf_cons 4);[constructor|].
       exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_type_sorted KN).
     * change(Typed(ε & lift_type)(lift_closed normal_type)(lift_closed(𝓤 4))).
       apply Structural.lift_closed_typed;exact(trace_type_sorted KN).
   + change(Typed(ε & lift_type & lift_closed normal_type)(lift_closed atomic_type)(lift_closed(𝓤 4))).
     apply Structural.lift_closed_typed;exact(trace_type_sorted KA).
 - change(Typed(ε & lift_type & lift_closed normal_type & lift_closed atomic_type)(lift_closed weak_type)(lift_closed(𝓤 4))).
   apply Structural.lift_closed_typed;exact(trace_type_sorted KW).
Qed.
Lemma fill_extra_family k:
 fill_extra(family_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)k)=
 family_template_with_families(NVar 1100)(NVar 1101)k.
Proof. destruct k as[k|];try destruct k;reflexivity. Qed.
Lemma fill_extra_constructor_type r:
 fill_extra(constructor_type_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r)=
 constructor_type_template_with_families(NVar 1100)(NVar 1101)r.
Proof. destruct r as[r| | | |];try destruct r;reflexivity. Qed.
Lemma fill_extra_constructor r:
 fill_extra(constructor_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r)=
 constructor_template_with_families(NVar 1100)(NVar 1101)r.
Proof. destruct r as[r| | | |];try destruct r;reflexivity. Qed.
Lemma specialize_history k:
 Typed extra_context(open_named[1103;1102;1101;1100](family_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)k))
  (open_named[1103;1102;1101;1100](NClosed(history_type k))) ->
 Typed(ε & lift_type & lift_closed normal_type)
  (open2_term(family_template_with_families(NVar 1100)(NVar 1101)k))(lift_closed(history_type k)).
Proof.
 intro H;pose proof(instantiate_extra (family_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)k) (NClosed(history_type k)))as I.
 rewrite fill_extra_family in I.
 apply I;
 [ destruct k as[k|];try destruct k;lazy;reflexivity
 | destruct k as[k|];try destruct k;lazy;reflexivity
 | destruct k as[k|];try destruct k;lazy;reflexivity
 | destruct k as[k|];try destruct k;lazy;reflexivity
 | destruct k as[k|];try destruct k;lazy;reflexivity
 | destruct k as[k|];try destruct k;lazy;reflexivity
 | exact H ].
Qed.
Lemma specialize_constructor_type r:
 Typed extra_context(open_named[1103;1102;1101;1100](constructor_type_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r))
  (open_named[1103;1102;1101;1100](NSort(constructor_rank r))) ->
 Typed(ε & lift_type & lift_closed normal_type)
  (open2_term(constructor_type_template_with_families(NVar 1100)(NVar 1101)r))(𝓤(constructor_rank r)).
Proof.
 intro H;pose proof(instantiate_extra (constructor_type_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r) (NSort(constructor_rank r)))as I.
 rewrite fill_extra_constructor_type in I.
 apply I;
 [ destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | exact H ].
Qed.
Lemma specialize_constructor r:
 Typed extra_context(open_named[1103;1102;1101;1100](constructor_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r))
  (open_named[1103;1102;1101;1100](constructor_type_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r)) ->
 Typed(ε & lift_type & lift_closed normal_type)
  (open2_term(constructor_template_with_families(NVar 1100)(NVar 1101)r))(open2_term(constructor_type_template_with_families(NVar 1100)(NVar 1101)r)).
Proof.
 intro H;pose proof(instantiate_extra (constructor_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r) (constructor_type_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r))as I.
 rewrite fill_extra_constructor,fill_extra_constructor_type in I.
 apply I;
 [ destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | destruct r as[r| | | |];try destruct r;lazy;reflexivity
 | exact H ].
Qed.
Lemma all_history_sorted k:Typed extra_context
 (open_named[1103;1102;1101;1100](family_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)k))
 (lift_closed(history_type k)).
Proof. destruct k as[k|];try destruct k;RkCheck.certify_with 32768. Qed.
Lemma all_constructor_type_sorted r:Typed extra_context
 (open_named[1103;1102;1101;1100](constructor_type_template_with_all(NVar 1100)(NVar 1101)(NVar 1102)(NVar 1103)r))
 (𝓤(constructor_rank r)).
Proof. destruct r as[r| | | |];try destruct r;RkCheck.certify_with 32768. Qed.
End PositiveNormalizationJointSignature.
Print Assumptions PositiveNormalizationJointSignature.all_history_sorted.
Print Assumptions PositiveNormalizationJointSignature.all_constructor_type_sorted.
