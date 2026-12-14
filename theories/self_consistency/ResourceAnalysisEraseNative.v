(** Actual source-indexed empty-multiset erasure graph construction.
    Erased argument/annotation need raw Gen4 only, never an Analysis proof.
    The five endpoints are shared literal indices. Scope/original typing of
    arbitrary native raw inhabitants is not inferred from the operation graph. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import BranchingCarrier ResourceCarrierBridge InternalBinary
 ResourceContextOperationsNative ResourceAnalysisNative ResourceAnalysisConstructors
 ResourceExpressionValidity ResourceResidualTransport NamedTemplates NamedAbstraction SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisEraseNative.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module D := ResourceCarrierBridge.ResourceCarrierBridge.
Module B := InternalBinary.InternalBinary.
Module O := ResourceContextOperationsNative.ResourceContextOperationsNative.
Module N := ResourceAnalysisNative.ResourceAnalysisNative.
Module NC := ResourceAnalysisConstructors.ResourceAnalysisConstructors.
Module E := ResourceExpressionValidity.ResourceExpressionValidity.
Module R := ResourceResidualTransport.ResourceResidualTransport.
Module T := ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.
Module BV := BranchingCarrierValidity.BranchingCarrierValidity.
Module NT := NamedTemplates.NamedTemplates.
Module NA := NamedAbstraction.NamedAbstraction.
Definition inputs := [(0,BC.C);(10,BC.C);(11,BC.C);(12,BC.C);(13,BC.C);(14,BC.C);
 (15,O.Num(NVar 10));(16,O.Num(NVar 11));(17,O.Succ(NVar 10)(NVar 11));
 (18,BC.G(NVar 12));(19,BC.G(NVar 13));(28,BC.G(NVar 14))].
Definition residual := E.Leaf(T.Check true(NVar 12)).
Definition body_context := O.Cons(NVar 11)(NVar 12)O.Nil.
Definition result_context := O.Cons(NVar 10)(NVar 12)O.Nil.
Definition call_with(c:N.rule->named)(r:N.rule)xs := napps(c r)(NVar 0::xs).
Definition constructors r := NClosed(N.constructor r).
Definition call := call_with constructors.
Definition body_with c := call_with c N.variable[NVar 11;NVar 12;NVar 16;NVar 18].
Definition body := body_with constructors.
Definition operations i := match i with
 |0=>NClosed B.succ_output_positive|1=>NClosed O.bound_positive
 |2=>NClosed O.outer_successor|_=>NClosed O.append_cons end.
Definition positive_successor_from ops := napps(ops 0)
 [D.Down(NVar 10);D.Down(NVar 11);NVar 17].
Definition positive_successor := positive_successor_from operations.
Definition bound_from ops := napps(ops 1)
 [NVar 11;NVar 12;O.Nil;O.Nil;positive_successor_from ops;NClosed O.bound_nil].
Definition bound := bound_from operations.
Definition outer_from ops := napps(ops 2)
 [NVar 11;NVar 10;NVar 12;O.Nil;O.Nil;NVar 17;NClosed O.outer_nil].
Definition outer := outer_from operations.
Definition empty_append := napps(NClosed O.append_nil)[O.Nil;NClosed O.context_nil].
Definition append_from ops := napps(ops 3)
 [NVar 10;NVar 12;O.Nil;O.Nil;O.Nil;NVar 15;empty_append].
Definition append := append_from operations.
Definition abstraction_with c ops := call_with c N.abstraction
 [NVar 13;N.VariableNode(NVar 11);N.RVar(NVar 12);body_context;NVar 12;residual;
  O.Nil;result_context;NVar 19;body_with c;bound_from ops;outer_from ops].
Definition abstraction := abstraction_with constructors operations.
Definition arguments_with c := call_with c N.nil[NVar 14;NVar 28].
Definition arguments := arguments_with constructors.
Definition source_with c ops := call_with c N.application
 [N.Lambda(NVar 13)(N.VariableNode(NVar 11));NVar 14;N.RAbs(N.RVar(NVar 12));
  result_context;O.Nil;NVar 12;residual;O.Nil;O.Nil;E.True;result_context;
  abstraction_with c ops;arguments_with c;append_from ops].
Definition source_body := source_with constructors operations.
Definition target_with c := call_with c N.variable[NVar 10;NVar 12;NVar 15;NVar 18].
Definition target_body := target_with constructors.
Definition source_indices :=
 [N.Apply(N.Lambda(NVar 13)(N.VariableNode(NVar 11)))(NVar 14);
  N.RApp(N.RAbs(N.RVar(NVar 12)))O.Nil;result_context;NVar 12;E.Both residual E.True].
Definition target_indices :=
 [N.VariableNode(NVar 10);N.RVar(NVar 12);result_context;NVar 12;residual].
Definition graph_type (inverse:bool) := close(npis inputs
 (napps(NClosed(N.graph false))(NVar 0::if inverse then target_indices else source_indices)))
 (ltac:(destruct inverse;reflexivity)).
Definition graph (inverse:bool) := close(nlams inputs(if inverse then target_body else source_body))
 (ltac:(destruct inverse;reflexivity)).
Definition type_template (inverse:bool) graph := npis inputs
 (napps graph(NVar 0::if inverse then target_indices else source_indices)).
Definition open_type (inverse:bool) : Term nat 1 :=
 match assemble(type_template inverse(NVar 90))[90]with Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted inverse : Typed(ε & N.graph_type)(open_type inverse)(𝓤 12).
Proof.
 destruct inverse;eapply RkCheck.check_sound with(fuel:=2048);
 [exact(wf_cons 4 wf_empty N.graph_type_sorted)|vm_compute;reflexivity
 |exact(wf_cons 4 wf_empty N.graph_type_sorted)|vm_compute;reflexivity].
Qed.
Theorem graph_type_sorted inverse : Typed ε(graph_type inverse)(𝓤 12).
Proof.
 pose proof(Typing.substitution_lemma RankSorts(N.graph false)N.graph_type
  (open_type inverse)(𝓤 12)(open_type_sorted inverse)(N.graph_sorted false))as H.
 assert(E:NT.evaluate(type_template inverse(NVar 90))(NT.singleton 90(N.graph false))=
  Some(subst(open_type inverse)(N.graph false))).
 { apply NT.evaluate_subst;destruct inverse;reflexivity. }
 assert(F:NT.evaluate(type_template inverse(NVar 90))(NT.singleton 90(N.graph false))=Some(graph_type inverse)).
 { rewrite(NT.evaluate_ext _ _ (NT.singleton 90(N.graph false))
   (NT.update(NT.names [])90(lift_closed(N.graph false)))).
   - rewrite <- NT.evaluate_substitute_named;destruct inverse;apply NT.close_evaluate.
   - intro x;unfold NT.singleton,NT.update,NT.names;rewrite lift_closed_zero;destruct(Nat.eqb x 90);reflexivity. }
 rewrite F in E;injection E as E;now rewrite E.
Qed.
Definition term_template (inverse:bool)c ops := nlams inputs(if inverse then target_with c else source_with c ops).
Definition abstract_constructors r := match r with
 |N.variable=>NVar 90|N.abstraction=>NVar 91|N.application=>NVar 92|N.nil=>NVar 93
 |r=>constructors r end.
Definition abstract_operations i := NVar(94+i).
Module NB := NamedBeta.NamedBeta.
Definition constructor_domain r := npis([(0,BC.C)]++N.args
 (NApp(NVar 88)(NVar 0))(NApp(NVar 89)(NVar 0))r)
 (N.conclusion(NApp(NVar 88)(NVar 0))(NApp(NVar 89)(NVar 0))r).
Definition parameters := [(88,NClosed N.graph_type);(89,NClosed N.graph_type);
 (90,constructor_domain N.variable);(91,constructor_domain N.abstraction);
 (92,constructor_domain N.application);(93,constructor_domain N.nil);
 (94,NClosed B.succ_output_positive_type);(95,NClosed O.bound_positive_type);
 (96,NClosed O.outer_successor_type);(97,NClosed O.append_cons_type)].
Definition parameter_values := [N.graph false;N.graph true;N.constructor N.variable;
 N.constructor N.abstraction;N.constructor N.application;N.constructor N.nil;
 B.succ_output_positive;O.bound_positive;O.outer_successor;O.append_cons].
Definition generic_type inverse := close(npis parameters(type_template inverse(NVar 88)))
 (ltac:(destruct inverse;reflexivity)).
Definition generic_term inverse := close(nlams parameters
 (term_template inverse abstract_constructors abstract_operations))
 (ltac:(destruct inverse;reflexivity)).
Lemma generic_type_sorted inverse : Typed ε(generic_type inverse)(𝓤 14).
Proof. destruct inverse;RkCheck.certify_with 2048. Qed.
Lemma generic_term_typed inverse : Typed ε(generic_term inverse)(generic_type inverse).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 2048(generic_term inverse)
  ε(generic_type inverse)14);[constructor|apply generic_type_sorted|].
 destruct inverse.
 - time vm_compute;reflexivity.
 - time vm_compute;reflexivity.
Qed.
Definition parameter_environment :=
 NT.update(NT.update(NT.update(NT.update(NT.update(NT.update(NT.update(NT.update
 (NT.update(NT.update(NT.names [])88(N.graph false))89(N.graph true))
 90(N.constructor N.variable))91(N.constructor N.abstraction))92(N.constructor N.application))
 93(N.constructor N.nil))94(B.succ_output_positive))95(O.bound_positive))96(O.outer_successor))97(O.append_cons).
Lemma evaluate_update_closed t x c(e:NT.environment 0) :
 NT.evaluate t(NT.update e x c)=NT.evaluate(NT.substitute_named x c t)e.
Proof. rewrite NT.evaluate_substitute_named,lift_closed_zero;reflexivity. Qed.
Lemma parameter_spine : NB.NamedSpine ε parameters(NT.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment.
 eapply NB.named_spine_cons with(U:=N.graph_type);[cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply N.graph_sorted|].
 eapply NB.named_spine_cons with(U:=N.graph_type);[cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply N.graph_sorted|].
 eapply NB.named_spine_cons with(U:=N.constructor_type N.variable);[rewrite !evaluate_update_closed;apply NT.close_evaluate|apply NC.constructor_typed|].
 eapply NB.named_spine_cons with(U:=N.constructor_type N.abstraction);[rewrite !evaluate_update_closed;apply NT.close_evaluate|apply NC.constructor_typed|].
 eapply NB.named_spine_cons with(U:=N.constructor_type N.application);[rewrite !evaluate_update_closed;apply NT.close_evaluate|apply NC.constructor_typed|].
 eapply NB.named_spine_cons with(U:=N.constructor_type N.nil);[rewrite !evaluate_update_closed;apply NT.close_evaluate|apply NC.constructor_typed|].
 eapply NB.named_spine_cons with(U:=B.succ_output_positive_type);[cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply B.succ_output_positive_typed|].
 eapply NB.named_spine_cons with(U:=O.bound_positive_type);[cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply O.bound_positive_typed|].
 eapply NB.named_spine_cons with(U:=O.outer_successor_type);[cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply O.outer_successor_typed|].
 eapply NB.named_spine_cons with(U:=O.append_cons_type);[cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply O.append_cons_typed|].
 constructor.
Qed.
Lemma parameter_type_filling inverse : NT.evaluate(type_template inverse(NVar 88))parameter_environment=
 Some(graph_type inverse).
Proof. unfold parameter_environment;rewrite !evaluate_update_closed;destruct inverse;apply NT.close_evaluate. Qed.
Lemma parameter_term_filling inverse :
 NT.evaluate(term_template inverse abstract_constructors abstract_operations)parameter_environment=Some(graph inverse).
Proof. unfold parameter_environment;rewrite !evaluate_update_closed;destruct inverse;apply NT.close_evaluate. Qed.
Lemma application_spine_steps n(f g:Term nat n) xs :
 RTC(step nat n)f g -> RTC(step nat n)(NB.apply_spine f xs)(NB.apply_spine g xs).
Proof. revert f g;induction xs;intros f g H;cbn[NB.apply_spine];[exact H|apply IHxs,NA.application_left_steps,H]. Qed.
Lemma named_spine_steps n(G:Ctx nat n)fields env args final :
 NB.NamedSpine G fields env args final -> forall body f r,
 NT.evaluate(nlams fields body)env=Some f -> NT.evaluate body final=Some r ->
 RTC(step nat n)(NB.apply_spine f args)r.
Proof.
 intro H;induction H as[e|x A fields e arg U args final HA Harg Hs IH];intros body f r Hf Hr.
 - cbn[nlams fold_right]in Hf;rewrite Hf in Hr;injection Hr as <-;reflexivity.
 - change(NT.evaluate(NLam x A(nlams fields body))e=Some f)in Hf.
   destruct(NA.named_application_result_steps _ e x A _ f arg Hf)as[g[Eg Hg]].
   cbn[NB.apply_spine];transitivity(NB.apply_spine g args).
   + apply application_spine_steps,Hg.
   + eapply IH;[exact Eg|exact Hr].
Qed.
Theorem graph_typed inverse : Typed ε(graph inverse)(graph_type inverse).
Proof.
 assert(H:Typed ε(NB.apply_spine(generic_term inverse)parameter_values)(graph_type inverse)).
 { eapply NB.named_spine_application;[exact parameter_spine|apply NT.close_evaluate
   |apply parameter_type_filling|apply generic_term_typed]. }
 eapply subject_reduction';[exact H|constructor|].
 eapply named_spine_steps;[exact parameter_spine|apply NT.close_evaluate|apply parameter_term_filling].
Qed.
End ResourceAnalysisEraseNative.
Print Assumptions ResourceAnalysisEraseNative.graph_type_sorted.
Print Assumptions ResourceAnalysisEraseNative.graph_typed.
