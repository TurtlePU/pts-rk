(** Both validity maps observe the literal wrapped Boolean. No eta law or
    comparison-coherence premise is used; Can2 comes from the input trace. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceComparisonArrow ResourceComparisonGuards
 BranchingCarrierValidity ResourceAnalysisEraseNative SortedLambdaCheck NamedTemplates NamedBeta NamedInstantiation.
Import ListNotations.
Module ResourceComparisonArrowValidity.
Import CommonCodes Core Structural.
Inductive result_kind := canonical | forward_validity | reverse_validity.
Definition result_conclusion k := match k with
 | canonical=>BranchingCarrierValidity.BranchingCarrierValidity.Can(ResourceComparisonArrow.ResourceComparisonArrow.wrapped_result(NVar 3))
 | forward_validity=>nArrow(BranchingCarrierValidity.BranchingCarrierValidity.Holds(NVar 3))(BranchingCarrierValidity.BranchingCarrierValidity.Holds(ResourceComparisonArrow.ResourceComparisonArrow.wrapped_result(NVar 3)))
 | reverse_validity=>nArrow(BranchingCarrierValidity.BranchingCarrierValidity.Holds(ResourceComparisonArrow.ResourceComparisonArrow.wrapped_result(NVar 3)))(BranchingCarrierValidity.BranchingCarrierValidity.Holds(NVar 3))
 end.
Definition type_template k tr := npis(ResourceComparisonArrow.ResourceComparisonArrow.inputs_from tr)(result_conclusion k).
Definition result_type k := close(type_template k(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace))(ltac:(destruct k;reflexivity)).
Definition child_guard cg := napps cg(map NVar[0;1;2;3;4]).
Definition inner_guard cg := napps(NClosed BranchingCarrierValidity.BranchingCarrierValidity.and_guard)
 [ResourceComparisonArrow.ResourceComparisonArrow.fixed_result GEmpty;NClosed(GuardedTables.GuardedTables.canonical 2 true);NVar 3;child_guard cg].
Definition body k cg := match k with
 |canonical=>napps(NClosed BranchingCarrierValidity.BranchingCarrierValidity.and_guard)
  [ResourceComparisonArrow.ResourceComparisonArrow.fixed_result TPi;NClosed(GuardedTables.GuardedTables.canonical 2 true);
   ResourceComparisonOperations.ResourceComparisonOperations.And(ResourceComparisonArrow.ResourceComparisonArrow.fixed_result GEmpty)(NVar 3);inner_guard cg]
 |forward_validity=>NLam 99(BranchingCarrierValidity.BranchingCarrierValidity.Holds(NVar 3))(NVar 99)
 |reverse_validity=>NLam 99(BranchingCarrierValidity.BranchingCarrierValidity.Holds(ResourceComparisonArrow.ResourceComparisonArrow.wrapped_result(NVar 3)))(NVar 99)
 end.
Definition term_template k tr cg := nlams(ResourceComparisonArrow.ResourceComparisonArrow.inputs_from tr)(body k cg).
Definition result k := close(term_template k(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)(NClosed ResourceComparisonGuards.ResourceComparisonGuards.guard))(ltac:(destruct k;reflexivity)).
Definition parameters := [(90,NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace_type);(91,ResourceComparisonGuards.ResourceComparisonGuards.type_template(NVar 90))].
Definition parameter_values := [ResourceComparisonOperations.ResourceComparisonOperations.trace;ResourceComparisonGuards.ResourceComparisonGuards.guard].
Definition generic_type k := close(npis parameters(type_template k(NVar 90)))(ltac:(destruct k;reflexivity)).
Definition generic_term k := close(nlams parameters(term_template k(NVar 90)(NVar 91)))(ltac:(destruct k;reflexivity)).
Lemma generic_type_sorted k : Typed ε(generic_type k)(𝓤 10).
Proof. destruct k;RkCheck.certify_with 2048. Qed.
Lemma generic_term_typed k : Typed ε(generic_term k)(generic_type k).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096(generic_term k)ε(generic_type k)10);
 [constructor|apply generic_type_sorted|].
 destruct k;time vm_compute;reflexivity.
Qed.
Definition parameter_environment := NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.names [])90 ResourceComparisonOperations.ResourceComparisonOperations.trace)91 ResourceComparisonGuards.ResourceComparisonGuards.guard.
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment.
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonOperations.ResourceComparisonOperations.trace_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonGuards.ResourceComparisonGuards.guard_type);
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceComparisonGuards.ResourceComparisonGuards.guard_typed|].
 constructor.
Qed.
Lemma type_filling k : NamedTemplates.NamedTemplates.evaluate(type_template k(NVar 90))parameter_environment=Some(result_type k).
Proof. unfold parameter_environment;rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;destruct k;apply NamedTemplates.NamedTemplates.close_evaluate. Qed.
Lemma term_filling k : NamedTemplates.NamedTemplates.evaluate(term_template k(NVar 90)(NVar 91))parameter_environment=Some(result k).
Proof. unfold parameter_environment;rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;destruct k;apply NamedTemplates.NamedTemplates.close_evaluate. Qed.
Lemma generic_type_evaluation k : NamedTemplates.NamedTemplates.evaluate
 (npis parameters(type_template k(NVar 90)))(NamedTemplates.NamedTemplates.names [])=Some(generic_type k).
Proof. destruct k;apply NamedTemplates.NamedTemplates.close_evaluate. Qed.
Lemma generic_term_evaluation k : NamedTemplates.NamedTemplates.evaluate
 (nlams parameters(term_template k(NVar 90)(NVar 91)))(NamedTemplates.NamedTemplates.names [])=Some(generic_term k).
Proof. destruct k;apply NamedTemplates.NamedTemplates.close_evaluate. Qed.
Theorem result_typed k : Typed ε(result k)(result_type k).
Proof.
 assert(H:Typed ε(NamedBeta.NamedBeta.apply_spine(generic_term k)parameter_values)(result_type k)).
 { eapply NamedBeta.NamedBeta.named_spine_application with(body:=type_template k(NVar 90))(F:=generic_type k);[exact parameter_spine|exact(generic_type_evaluation k)|apply type_filling|apply generic_term_typed]. }
 eapply subject_reduction';[exact H|constructor|].
 eapply ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.named_spine_steps with(body:=term_template k(NVar 90)(NVar 91));[exact parameter_spine|exact(generic_term_evaluation k)|apply term_filling].
Qed.
Definition open_type k : Term nat 1 := match assemble(type_template k(NVar 90))[90]with
 |Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted k : Typed(ε & ResourceComparisonOperations.ResourceComparisonOperations.trace_type)(open_type k)(𝓤 9).
Proof. destruct k;RkCheck.certify_with 2048. Qed.
Theorem result_type_sorted k : Typed ε(result_type k)(𝓤 9).
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed(type_template k(NVar 90))90
 ResourceComparisonOperations.ResourceComparisonOperations.trace ResourceComparisonOperations.ResourceComparisonOperations.trace_type(open_type k)(𝓤 9)(result_type k));
 [destruct k;reflexivity|destruct k;apply NamedTemplates.NamedTemplates.close_evaluate|exact ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted|apply open_type_sorted].
Qed.
Definition guard := result canonical.
Definition guard_type := result_type canonical.
Theorem guard_typed : Typed ε guard guard_type.
Proof. apply result_typed. Qed.
Definition forward := result forward_validity.
Definition forward_type := result_type forward_validity.
Theorem forward_typed : Typed ε forward forward_type.
Proof. apply result_typed. Qed.
Definition reverse := result reverse_validity.
Definition reverse_type := result_type reverse_validity.
Theorem reverse_typed : Typed ε reverse reverse_type.
Proof. apply result_typed. Qed.
End ResourceComparisonArrowValidity.
Print Assumptions ResourceComparisonArrowValidity.guard_typed.
Print Assumptions ResourceComparisonArrowValidity.forward_typed.
Print Assumptions ResourceComparisonArrowValidity.reverse_typed.
Print Assumptions ResourceComparisonArrowValidity.result_type_sorted.

