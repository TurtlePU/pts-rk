(** Output canonicality is derived from the six operational graph rules.
    The induction motive is Unit3 -> Can2(Eval e), of exact rank4.
    Valid(e) itself remains at rank1. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation DefEq AbstractRewriting Reduction.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisNative ResourceComparisonGuards
  BranchingCarrierValidity LowValidityRankPilot NamedInstantiation SortedLambdaCheck ResourceAnalysisValidityTypes NamedTemplates NamedAbstraction.
Import ListNotations.
Module ResourceAnalysisValidity.
Import CommonCodes Core Structural.
Module N := ResourceAnalysisNative.ResourceAnalysisNative.
Module CG := ResourceComparisonGuards.ResourceComparisonGuards.
Module V := BranchingCarrierValidity.BranchingCarrierValidity.
Module L := LowValidityRankPilot.LowValidityRankPilot.
Module E := ResourceExpressionValidity.ResourceExpressionValidity.
Module GT := GuardedTables.GuardedTables.
Module T := ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.
Definition guarded e := nArrow(NClosed L.unit3)(V.Can(E.Eval e)).
Definition motive := nlams N.indices(guarded(NVar 5)).
Definition invoke h := NApp h(NVar 80).
Definition cmp_guard cg x y z b w := napps cg[x;y;z;b;w].
Definition and_guard x gx y gy := napps(NClosed V.and_guard)[x;gx;y;gy].
Definition case_body cg r := match r with
 |N.constant=>cmp_guard cg(NVar 40)(NVar 0)(NVar 41)(NVar 42)(NVar 44)
 |N.variable=>napps(NClosed(T.checker_guard true))[NVar 41;NVar 43]
 |N.abstraction=>invoke(NVar 49)
 |N.application=>and_guard(E.Eval(NVar 46))(invoke(NVar 51))
   (E.Eval(NVar 49))(invoke(NVar 52))
 |N.nil=>NClosed(GT.canonical 2 true)
 |N.cons=>and_guard(V.And(E.Eval(NVar 47))(NVar 52))
   (and_guard(E.Eval(NVar 47))(invoke(NVar 53))(NVar 52)
     (cmp_guard cg(NVar 46)(NVar 41)(NVar 51)(NVar 52)(NVar 55)))
   (E.Eval(NVar 49))(invoke(NVar 54))
 end.
Definition case cg r := nlams(N.args motive motive r++[(80,NClosed L.unit3)])(case_body cg r).
Definition inputs := ResourceAnalysisValidityTypes.ResourceAnalysisValidityTypes.inputs.
Definition guard_type := ResourceAnalysisValidityTypes.ResourceAnalysisValidityTypes.guard_type.
Definition guard_type_sorted := ResourceAnalysisValidityTypes.ResourceAnalysisValidityTypes.guard_type_sorted.
Definition guard_template arguments cg := nlams(inputs arguments)
 (NApp(napps(NVar 6)([motive;motive]++map(case cg)N.rules))(NClosed L.star3)).
Definition guard arguments := close(guard_template arguments(NClosed CG.guard))
 (ltac:(destruct arguments;reflexivity)).
Module NT := NamedTemplates.NamedTemplates.
Module VT := ResourceAnalysisValidityTypes.ResourceAnalysisValidityTypes.
Definition case_from trace cg r := nlams(N.args_from trace motive motive r++[(80,NClosed L.unit3)])(case_body cg r).
Definition skeleton (arguments:bool) g trace cg := nlams(VT.inputs_from g)
 (NApp(napps(NVar 6)([motive;motive]++map(case_from trace cg)N.rules))(NClosed L.star3)).
Definition inline_guard arguments trace cg :=
 skeleton arguments(N.graph_template arguments trace)trace cg.
Definition abstract_template arguments trace :=
 NLam 90(CG.type_template trace)(inline_guard arguments trace(NVar 90)).
Definition abstract_type arguments trace :=
 nArrow(CG.type_template trace)(VT.type_template(N.graph_template arguments trace)).
Definition open_abstract arguments : Term nat 1 :=
 match assemble(abstract_template arguments(NVar 92))[92]with Some t=>t|None=>𝓤 0 end.
Definition open_abstract_type arguments : Term nat 1 :=
 match assemble(abstract_type arguments(NVar 92))[92]with Some t=>t|None=>𝓤 0 end.
Lemma open_abstract_type_sorted arguments :
 Typed(ε & N.CMP.trace_type)(open_abstract_type arguments)(𝓤 13).
Proof. destruct arguments;RkCheck.certify_with 2048. Qed.
Lemma open_abstract_typed arguments :
 Typed(ε & N.CMP.trace_type)(open_abstract arguments)(open_abstract_type arguments).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 2048(open_abstract arguments)
  (ε & N.CMP.trace_type)(open_abstract_type arguments)13).
 - exact(wf_cons 5 wf_empty N.CMP.trace_type_sorted).
 - apply open_abstract_type_sorted.
 - destruct arguments;time vm_compute;reflexivity.
Qed.
Definition abstract_closed arguments := close
 (NLam 90(NClosed CG.guard_type)(guard_template arguments(NVar 90)))
 (ltac:(destruct arguments;reflexivity)).
Lemma graph_inline arguments n(e:NT.environment n) :
 NT.evaluate(N.graph_template arguments(NClosed N.CMP.trace))e=
 NT.evaluate(NClosed(N.graph arguments))e.
Proof. destruct arguments;apply NT.evaluate_close. Qed.
Lemma comparison_type_inline n(e:NT.environment n) :
 NT.evaluate(CG.type_template(NClosed N.CMP.trace))e=NT.evaluate(NClosed CG.guard_type)e.
Proof. apply NT.evaluate_close. Qed.
Lemma plug_closed x c t : NT.plug x(NClosed c)t=NT.substitute_named x c t.
Proof. induction t;cbn[NT.plug NT.substitute_named];try rewrite IHt1;try rewrite IHt2;reflexivity. Qed.
Lemma guard_holes arguments tr : abstract_template arguments(NClosed tr)=
 NT.plug 93(N.graph_template arguments(NClosed tr))
 (NT.plug 94(CG.type_template(NClosed tr))
  (NLam 90(NVar 94)(skeleton arguments(NVar 93)(NClosed tr)(NVar 90)))).
Proof. destruct arguments;reflexivity. Qed.
Lemma type_holes arguments tr : abstract_type arguments(NClosed tr)=
 NT.plug 93(N.graph_template arguments(NClosed tr))
 (NT.plug 94(CG.type_template(NClosed tr))
  (nArrow(NVar 94)(VT.type_template(NVar 93)))).
Proof. destruct arguments;reflexivity. Qed.
Lemma abstract_evaluation arguments :
 NT.evaluate(abstract_template arguments(NClosed N.CMP.trace))(NT.names [])=Some(abstract_closed arguments).
Proof.
 rewrite guard_holes.
 rewrite(NT.plug_congruence _ 93 _ (NClosed(N.graph arguments))(graph_inline arguments)).
 rewrite plug_closed,NT.evaluate_substitute_named.
 rewrite(NT.plug_congruence _ 94 _ (NClosed CG.guard_type)comparison_type_inline).
 rewrite plug_closed,<-NT.evaluate_substitute_named.
 destruct arguments;apply NT.close_evaluate.
Qed.
Lemma abstract_type_evaluation arguments :
 NT.evaluate(abstract_type arguments(NClosed N.CMP.trace))(NT.names [])=
 Some(Arrow CG.guard_type(guard_type arguments)).
Proof.
 rewrite type_holes.
 rewrite(NT.plug_congruence _ 93 _ (NClosed(N.graph arguments))(graph_inline arguments)).
 rewrite plug_closed,NT.evaluate_substitute_named.
 rewrite(NT.plug_congruence _ 94 _ (NClosed CG.guard_type)comparison_type_inline).
 rewrite plug_closed,<-NT.evaluate_substitute_named.
 change (NT.evaluate(nArrow(NClosed CG.guard_type)(VT.type_template(NClosed(N.graph arguments))))(NT.names [])=Some(Arrow CG.guard_type(guard_type arguments))).
 cbn[nArrow NT.evaluate].
 rewrite (NT.evaluate_close (VT.type_template(NClosed(N.graph arguments))) (ltac:(destruct arguments;reflexivity))).
 rewrite !lift_closed_zero;reflexivity.
Qed.
Lemma abstract_substitute tr arguments :
 NT.substitute_named 92 tr(abstract_template arguments(NVar 92))=abstract_template arguments(NClosed tr).
Proof. destruct arguments;reflexivity. Qed.
Lemma type_substitute tr arguments :
 NT.substitute_named 92 tr(abstract_type arguments(NVar 92))=abstract_type arguments(NClosed tr).
Proof. destruct arguments;reflexivity. Qed.
Lemma fill_abstract arguments : subst(open_abstract arguments)N.CMP.trace=abstract_closed arguments.
Proof.
 assert(E:NT.evaluate(abstract_template arguments(NVar 92))(NT.singleton 92 N.CMP.trace)=
  Some(subst(open_abstract arguments)N.CMP.trace)).
 { apply NT.evaluate_subst;destruct arguments;reflexivity. }
 assert(F:NT.evaluate(abstract_template arguments(NVar 92))(NT.singleton 92 N.CMP.trace)=Some(abstract_closed arguments)).
 { rewrite(NT.evaluate_ext _ _(NT.singleton 92 N.CMP.trace)(NT.update(NT.names [])92(lift_closed N.CMP.trace))).
   - rewrite <-NT.evaluate_substitute_named,abstract_substitute;apply abstract_evaluation.
   - intro x;unfold NT.singleton,NT.update,NT.names;rewrite lift_closed_zero;destruct(PeanoNat.Nat.eqb x 92);reflexivity. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym E)F)).
Qed.
Lemma fill_type arguments : subst(open_abstract_type arguments)N.CMP.trace=Arrow CG.guard_type(guard_type arguments).
Proof.
 assert(E:NT.evaluate(abstract_type arguments(NVar 92))(NT.singleton 92 N.CMP.trace)=
  Some(subst(open_abstract_type arguments)N.CMP.trace)).
 { apply NT.evaluate_subst;destruct arguments;reflexivity. }
 assert(F:NT.evaluate(abstract_type arguments(NVar 92))(NT.singleton 92 N.CMP.trace)=Some(Arrow CG.guard_type(guard_type arguments))).
 { rewrite(NT.evaluate_ext _ _(NT.singleton 92 N.CMP.trace)(NT.update(NT.names [])92(lift_closed N.CMP.trace))).
   - rewrite <-NT.evaluate_substitute_named,type_substitute;apply abstract_type_evaluation.
   - intro x;unfold NT.singleton,NT.update,NT.names;rewrite lift_closed_zero;destruct(PeanoNat.Nat.eqb x 92);reflexivity. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym E)F)).
Qed.
Lemma abstract_closed_typed arguments :
 Typed ε(abstract_closed arguments)(Arrow CG.guard_type(guard_type arguments)).
Proof.
 pose proof(Typing.substitution_lemma RankSorts N.CMP.trace N.CMP.trace_type
  (open_abstract arguments)(open_abstract_type arguments)(open_abstract_typed arguments)N.CMP.trace_sorted)as H.
 rewrite fill_abstract,fill_type in H;exact H.
Qed.
Definition open_guard arguments : Term nat 1 := match assemble(guard_template arguments(NVar 90))[90]with
 |Some t=>t|None=>𝓤 0 end.
Lemma guard_beta arguments : app(abstract_closed arguments)CG.guard ↠ᵝ guard arguments.
Proof.
 eapply(NamedAbstraction.NamedAbstraction.named_application_steps 0(NT.names [])90
  (NClosed CG.guard_type)(guard_template arguments(NVar 90))).
 - apply NT.close_evaluate.
 - rewrite <-(lift_closed_zero CG.guard)at 1.
   rewrite <-NT.evaluate_substitute_named;destruct arguments;apply NT.close_evaluate.
Qed.
Theorem guard_typed arguments : Typed ε(guard arguments)(guard_type arguments).
Proof.
 eapply subject_reduction';[eapply arrow_application;[apply abstract_closed_typed|exact CG.guard_typed]
 |exact wf_empty|apply guard_beta].
Qed.
End ResourceAnalysisValidity.
Print Assumptions ResourceAnalysisValidity.guard_type_sorted.
Print Assumptions ResourceAnalysisValidity.guard_typed.
