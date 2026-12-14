(** A native separator for the exact constant/classifier mismatch.
    The output predicate still eliminates at U4. Raw C1 selects TYPES by
    using U0 -> U4 as its rank-one answer carrier; no cumulativity is used.
    Every Analysis constructor maps to the inhabited Unit4, but a purported
    constant proof at an arrow classifier maps to an arbitrary X : U4. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisNative
  SortedLambdaCheck NamedBeta NamedInstantiation.
Import ListNotations.

Module ResourceAnalysisIndexSeparation.
Import CommonCodes Core Structural.

Definition unit4 := Arrow BranchingCarrier.BranchingCarrier.carrier
  BranchingCarrier.BranchingCarrier.carrier.
Definition star4 := lam BranchingCarrier.BranchingCarrier.carrier (var fzero).
Definition type_carrier : closed_term := Arrow (𝓤 0) (𝓤 4).
Definition pack (t : named) := NLam 950 (NSort 0) t.
Definition select_type (d : named) (leaf : tag -> named) (pair_value : named) :=
  NApp (napps d ([NClosed type_carrier] ++
    map (fun t => pack (leaf t)) InternalCarrier.InternalCarrier.tags ++
    [nlams [(951,NClosed type_carrier);(952,NClosed type_carrier)]
      (pack pair_value)])) (NSort 0).
Definition classifier_type X A := select_type A
  (fun t => match t with NZero => NClosed unit4 | _ => X end) X.
Definition proof_type X d A := select_type d
  (fun t => match t with CSort => classifier_type X A
    | _ => NClosed unit4 end) (NClosed unit4).
Definition term_motive := nlams ResourceAnalysisNative.ResourceAnalysisNative.indices
  (proof_type (NVar 90) (NVar 2) (NVar 4)).
Definition args_motive := nlams ResourceAnalysisNative.ResourceAnalysisNative.indices
  (NClosed unit4).
Definition case r := nlams
  (ResourceAnalysisNative.ResourceAnalysisNative.args term_motive args_motive r)
  (NClosed star4).
Definition case_from trace r := nlams
  (ResourceAnalysisNative.ResourceAnalysisNative.args_from trace term_motive args_motive r)
  (NClosed star4).
Definition wrong_classifier := ResourceAnalysisNative.ResourceAnalysisNative.ArrowT
  ResourceContextOperationsNative.ResourceContextOperationsNative.Nil
  ResourceAnalysisNative.ResourceAnalysisNative.Ground.
Definition source_term := ResourceAnalysisNative.ResourceAnalysisNative.Sort
  ResourceAnalysisNative.ResourceAnalysisNative.Ground.
Definition wrong_analysis s e := ResourceAnalysisNative.ResourceAnalysisNative.Analysis
  s source_term ResourceAnalysisNative.ResourceAnalysisNative.RC
  ResourceContextOperationsNative.ResourceContextOperationsNative.Nil
  wrong_classifier e.
Definition wrong_analysis_from graph s e := napps graph
  [s;source_term;ResourceAnalysisNative.ResourceAnalysisNative.RC;
   ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;
   wrong_classifier;e].
Definition parameters_from graph := [(0,BranchingCarrier.BranchingCarrier.C);
  (90,NSort 4);(91,ResourceExpressionValidity.ResourceExpressionValidity.E);
  (92,wrong_analysis_from graph (NVar 0) (NVar 91))].
Definition parameters := parameters_from
  (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false)).
Definition type_template graph := npis(parameters_from graph)(NVar 90).
Definition term_template trace := nlams(parameters_from
  (ResourceAnalysisNative.ResourceAnalysisNative.graph_template false trace))
  (napps (NVar 92) ([term_motive;args_motive] ++
    map (case_from trace) ResourceAnalysisNative.ResourceAnalysisNative.rules)).
Definition separator_type := close(type_template
  (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false)))eq_refl.
Definition trace_parameters := [(93,NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace_type)].
Definition generic_type := close(npis trace_parameters(type_template
  (ResourceAnalysisNative.ResourceAnalysisNative.graph_template false(NVar 93))))eq_refl.
Definition generic_term := close(nlams trace_parameters(term_template(NVar 93)))eq_refl.
Definition separator := app generic_term ResourceComparisonOperations.ResourceComparisonOperations.trace.

Theorem unit4_sorted : Typed ε unit4 (𝓤 4).
Proof. RkCheck.certify_with 256. Qed.
Theorem star4_typed : Typed ε star4 unit4.
Proof. RkCheck.certify_with 256. Qed.
Theorem type_carrier_sorted : Typed ε type_carrier (𝓤 1).
Proof. RkCheck.certify_with 64. Qed.
Theorem separator_type_sorted : Typed ε separator_type (𝓤 13).
Proof.
  eapply(NamedInstantiation.NamedInstantiation.instantiate_closed
    (type_template(NVar 98))98(ResourceAnalysisNative.ResourceAnalysisNative.graph false)
    ResourceAnalysisNative.ResourceAnalysisNative.graph_type
    (match assemble(type_template(NVar 98))[98] with Some t=>t|None=>𝓤 0 end)(𝓤 13));
    [reflexivity|apply NamedTemplates.NamedTemplates.close_evaluate|
     apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
  RkCheck.certify_with 1024.
Qed.
Theorem generic_type_sorted : Typed ε generic_type (𝓤 13).
Proof. RkCheck.certify_with 4096. Qed.
Theorem generic_term_typed : Typed ε generic_term generic_type.
Proof.
  apply (SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
    8192 generic_term ε generic_type 13).
  - constructor.
  - exact generic_type_sorted.
  - vm_compute; reflexivity.
Qed.

Lemma graph_inline n(e:NamedTemplates.NamedTemplates.environment n) :
  NamedTemplates.NamedTemplates.evaluate
    (ResourceAnalysisNative.ResourceAnalysisNative.graph_template false
      (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)) e =
  NamedTemplates.NamedTemplates.evaluate
    (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false)) e.
Proof. apply NamedTemplates.NamedTemplates.evaluate_close. Qed.
Lemma type_hole graph : type_template graph =
  NamedTemplates.NamedTemplates.plug 98 graph(type_template(NVar 98)).
Proof. reflexivity. Qed.
Lemma plug_closed x c t : NamedTemplates.NamedTemplates.plug x(NClosed c)t =
  NamedTemplates.NamedTemplates.substitute_named x c t.
Proof.
  induction t;cbn[NamedTemplates.NamedTemplates.plug NamedTemplates.NamedTemplates.substitute_named];
    try rewrite IHt1,IHt2;reflexivity.
Qed.
Definition trace_environment := NamedTemplates.NamedTemplates.update
  (NamedTemplates.NamedTemplates.names [])93 ResourceComparisonOperations.ResourceComparisonOperations.trace.
Lemma evaluate_update_closed t x c(e:NamedTemplates.NamedTemplates.environment 0) :
  NamedTemplates.NamedTemplates.evaluate t(NamedTemplates.NamedTemplates.update e x c)=
  NamedTemplates.NamedTemplates.evaluate(NamedTemplates.NamedTemplates.substitute_named x c t)e.
Proof.
  rewrite NamedTemplates.NamedTemplates.evaluate_substitute_named,lift_closed_zero;reflexivity.
Qed.
Lemma trace_spine : NamedBeta.NamedBeta.NamedSpine ε trace_parameters
  (NamedTemplates.NamedTemplates.names [])
  [ResourceComparisonOperations.ResourceComparisonOperations.trace] trace_environment.
Proof.
  unfold trace_parameters,trace_environment.
  eapply NamedBeta.NamedBeta.named_spine_cons
    with(U:=ResourceComparisonOperations.ResourceComparisonOperations.trace_type).
  - cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity.
  - apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted.
  - constructor.
Qed.
Lemma filled_type : NamedTemplates.NamedTemplates.evaluate
  (type_template(ResourceAnalysisNative.ResourceAnalysisNative.graph_template false(NVar 93)))
  trace_environment=Some separator_type.
Proof.
  unfold trace_environment.
  rewrite evaluate_update_closed.
  change(NamedTemplates.NamedTemplates.evaluate(type_template
    (ResourceAnalysisNative.ResourceAnalysisNative.graph_template false
      (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)))
    (NamedTemplates.NamedTemplates.names [])=Some separator_type).
  rewrite type_hole.
  rewrite(NamedTemplates.NamedTemplates.plug_congruence _ 98 _
    (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))graph_inline).
  rewrite plug_closed;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Theorem separator_typed : Typed ε separator separator_type.
Proof.
  change(Typed ε(NamedBeta.NamedBeta.apply_spine generic_term
    [ResourceComparisonOperations.ResourceComparisonOperations.trace])separator_type).
  eapply NamedBeta.NamedBeta.named_spine_application
    with(fields:=trace_parameters)(e:=NamedTemplates.NamedTemplates.names [])
    (F:=generic_type)(body:=type_template
      (ResourceAnalysisNative.ResourceAnalysisNative.graph_template false(NVar 93))).
  - exact trace_spine.
  - apply NamedTemplates.NamedTemplates.close_evaluate.
  - exact filled_type.
  - exact generic_term_typed.
Qed.

End ResourceAnalysisIndexSeparation.
Print Assumptions ResourceAnalysisIndexSeparation.separator_type_sorted.
Print Assumptions ResourceAnalysisIndexSeparation.separator_typed.
