(** Reverse validity for the literal two-occurrence residual. Diagonal
    traversal supplies both generation and truth of the actual comparison;
    the four missing conjuncts are constructed, never admission premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceDuplicateResidual ResourceDuplicateTypeValidity
 ResourceComparisonDiagonalGeneration ResourceComparisonDiagonalValidity
 ResourceAnalysisDuplicateNative NamedInstantiation SortedLambdaCheck.
Import ListNotations.
Module ResourceDuplicateInverse.
Import CommonCodes Core Structural.
Import ResourceComparisonDiagonal.ResourceComparisonDiagonal.
Import ResourceDuplicateTypeValidity.ResourceDuplicateTypeValidity.

Definition type_leaf t := ResourceExpressionValidity.ResourceExpressionValidity.Leaf(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.Check true t).
Definition head_type_code := Head(NVar 0)(NVar 1)(NVar 2).
Definition programs := [type_leaf head_type_code;type_leaf(NVar 0);type_leaf(NVar 1);
 NVar 8;ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 10);
 NVar 9;ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 11);
 ResourceExpressionValidity.ResourceExpressionValidity.Leaf(Result(NVar 0)(NVar 4));
 ResourceExpressionValidity.ResourceExpressionValidity.Leaf(Result(NVar 1)(NVar 6))].
Definition input_residual := ResourceDuplicateResidual.ResourceDuplicateResidual.Input
 (type_leaf head_type_code)(type_leaf(NVar 0))(type_leaf(NVar 1))
 (NVar 8)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 10))
 (NVar 9)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 11))
 (ResourceExpressionValidity.ResourceExpressionValidity.Leaf(Result(NVar 0)(NVar 4)))
 (ResourceExpressionValidity.ResourceExpressionValidity.Leaf(Result(NVar 1)(NVar 6))).
Definition output_residual := ResourceDuplicateResidual.ResourceDuplicateResidual.Output
 (type_leaf head_type_code)(NVar 8)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 10))
 (NVar 9)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 11)).
Definition guard_fields := combine(seq 20 9)
 (map(fun p=>BranchingCarrierValidity.BranchingCarrierValidity.Can
  (ResourceExpressionValidity.ResourceExpressionValidity.Eval p))programs).
Definition fields_from d := [(0,BranchingCarrier.BranchingCarrier.C);(1,BranchingCarrier.BranchingCarrier.C);(2,BranchingCarrier.BranchingCarrier.C);(3,BranchingCarrier.BranchingCarrier.G(NVar 2));
 (4,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 0)(NVar 0));
 (5,napps d[NVar 0;NVar 4]);
 (6,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 1)(NVar 1));
 (7,napps d[NVar 1;NVar 6]);
 (8,ResourceExpressionValidity.ResourceExpressionValidity.E);
 (9,ResourceExpressionValidity.ResourceExpressionValidity.E);
 (10,BranchingCarrierValidity.BranchingCarrierValidity.B);
 (11,BranchingCarrierValidity.BranchingCarrierValidity.B)]++guard_fields.
Definition fields := fields_from(NClosed diagonal).
Definition conclusion := nArrow(ResourceExpressionValidity.ResourceExpressionValidity.Valid output_residual)
 (ResourceExpressionValidity.ResourceExpressionValidity.Valid input_residual).
Definition type_template d := npis(fields_from d)conclusion.
Definition inverse_type := close(type_template(NClosed diagonal))eq_refl.
Definition residual_arguments := programs++map NVar(seq 20 9).
Definition body_from generation validity domain_a domain_b project reassemble :=
 let ga:=napps generation[NVar 0;NVar 4;NVar 5] in
 let gb:=napps generation[NVar 1;NVar 6;NVar 7] in
 let ht:=napps project(residual_arguments++[NVar 99]) in
 let domain_args:=[NVar 0;NVar 1;NVar 2;ga;gb;NVar 3;ht] in
 NLam 99(ResourceExpressionValidity.ResourceExpressionValidity.Valid output_residual)
 (napps reassemble(residual_arguments++[napps domain_a domain_args;napps domain_b domain_args;
   napps validity[NVar 0;NVar 4;NVar 5];napps validity[NVar 1;NVar 6;NVar 7];NVar 99])).
Definition term_template d generation validity domain_a domain_b project reassemble :=
 nlams(fields_from d)(body_from generation validity domain_a domain_b project reassemble).
Definition inverse := close(term_template(NClosed diagonal)
 (NClosed ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation)
 (NClosed ResourceComparisonDiagonalValidity.ResourceComparisonDiagonalValidity.validity)
 (NClosed(domain true))(NClosed(domain false))
 (NClosed ResourceDuplicateResidual.ResourceDuplicateResidual.head)
 (NClosed ResourceDuplicateResidual.ResourceDuplicateResidual.reassemble))eq_refl.

Definition open_type : Term nat 1 := match assemble(type_template(NVar 90))[90]with
 |Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted : Typed(ε & diagonal_type)open_type(𝓤 7).
Proof. RkCheck.certify_with 4096. Qed.
Theorem inverse_type_sorted : Typed ε inverse_type(𝓤 7).
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed
  (type_template(NVar 90))90 diagonal diagonal_type open_type(𝓤 7));
 [reflexivity|reflexivity|exact diagonal_sorted|exact open_type_sorted].
Qed.
Definition parameters := [(90,NClosed diagonal_type);
 (91,ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.type_template(NVar 90));
 (92,ResourceComparisonDiagonalValidity.ResourceComparisonDiagonalValidity.type_template(NVar 90));
 (93,NClosed(domain_type true));(94,NClosed(domain_type false));
 (95,NClosed ResourceDuplicateResidual.ResourceDuplicateResidual.head_type);
 (96,NClosed ResourceDuplicateResidual.ResourceDuplicateResidual.reassemble_type)].
Definition parameter_values := [diagonal;
 ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation;
 ResourceComparisonDiagonalValidity.ResourceComparisonDiagonalValidity.validity;
 domain true;domain false;ResourceDuplicateResidual.ResourceDuplicateResidual.head;
 ResourceDuplicateResidual.ResourceDuplicateResidual.reassemble].
Definition generic_type := close(npis parameters(type_template(NVar 90)))eq_refl.
Definition generic_term := close(nlams parameters(term_template(NVar 90)
 (NVar 91)(NVar 92)(NVar 93)(NVar 94)(NVar 95)(NVar 96)))eq_refl.
Lemma generic_type_sorted : Typed ε generic_type(𝓤 8).
Proof. RkCheck.certify_with 4096. Qed.
Lemma generic_term_typed : Typed ε generic_term generic_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096
  generic_term ε generic_type 8);[constructor|exact generic_type_sorted|].
 vm_compute;reflexivity.
Qed.
Definition parameter_environment := fold_left(fun e xv=>NamedTemplates.NamedTemplates.update e(fst xv)(snd xv))
 (combine(map fst parameters)parameter_values)(NamedTemplates.NamedTemplates.names []).
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment;cbn[map combine fold_left fst snd].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=diagonal_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|exact diagonal_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_type);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate
 |exact ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonalValidity.ResourceComparisonDiagonalValidity.validity_type);
 [rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate
 |exact ResourceComparisonDiagonalValidity.ResourceComparisonDiagonalValidity.validity_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=domain_type true);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply domain_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=domain_type false);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply domain_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceDuplicateResidual.ResourceDuplicateResidual.head_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceDuplicateResidual.ResourceDuplicateResidual.head_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceDuplicateResidual.ResourceDuplicateResidual.reassemble_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceDuplicateResidual.ResourceDuplicateResidual.reassemble_typed|].
 constructor.
Qed.
Lemma parameter_type_filling : NamedTemplates.NamedTemplates.evaluate(type_template(NVar 90))parameter_environment=Some inverse_type.
Proof.
 unfold parameter_environment,parameters,parameter_values;cbn[map combine fold_left fst snd].
 rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;
 apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Lemma parameter_term_filling : NamedTemplates.NamedTemplates.evaluate
 (term_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)(NVar 95)(NVar 96))parameter_environment=Some inverse.
Proof.
 unfold parameter_environment,parameters,parameter_values;cbn[map combine fold_left fst snd].
 rewrite !ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.evaluate_update_closed;
 apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Theorem inverse_typed : Typed ε inverse inverse_type.
Proof.
 assert(H:Typed ε(NamedBeta.NamedBeta.apply_spine generic_term parameter_values)inverse_type).
 { eapply NamedBeta.NamedBeta.named_spine_application with(body:=type_template(NVar 90))(F:=generic_type);
   [exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate
   |exact parameter_type_filling|exact generic_term_typed]. }
 eapply subject_reduction';[exact H|constructor|].
 eapply ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.named_spine_steps with
 (body:=term_template(NVar 90)(NVar 91)(NVar 92)(NVar 93)(NVar 94)(NVar 95)(NVar 96));
 [exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate|exact parameter_term_filling].
Qed.
End ResourceDuplicateInverse.
Print Assumptions ResourceDuplicateInverse.inverse_typed.
