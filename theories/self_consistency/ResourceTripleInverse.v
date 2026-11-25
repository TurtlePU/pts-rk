(** Reverse validity for the literal three-occurrence residual. A/B/C
    checks come from the complete head check; diagonal truth is constructed.
    The wrapped Boolean stays literal. Only its Holds observation converts
    to the child observation; no Boolean eta/equality is asserted. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceTripleResidual ResourceTripleTypeValidity
 ResourceComparisonArrow ResourceComparisonDiagonalGeneration ResourceComparisonDiagonalValidity
 NamedInstantiation SortedLambdaCheck NamedBeta ResourceAnalysisEraseNative.
Import ListNotations.
Module ResourceTripleInverse.
Import CommonCodes Core Structural ResourceComparisonDiagonal.ResourceComparisonDiagonal
 ResourceTripleTypeValidity.ResourceTripleTypeValidity.
Import ResourceResidualTransport.ResourceResidualTransport.
Definition type_leaf t := E.Leaf(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.Check true t).
Definition head_code := Head(NVar 0)(NVar 1)(NVar 2)(NVar 3).
Definition wrapped b := ResourceComparisonArrow.ResourceComparisonArrow.wrapped_result b.
Definition programs := [type_leaf head_code;type_leaf(NVar 0);type_leaf(NVar 1);type_leaf(NVar 2);
 NVar 11;E.Leaf(NVar 14);NVar 12;E.Leaf(NVar 15);NVar 13;E.Leaf(NVar 16);
 E.Leaf(Result(NVar 0)(NVar 5));E.Leaf(wrapped(Result(NVar 1)(NVar 7)));
 E.Leaf(Result(NVar 2)(NVar 9));E.Leaf(wrapped(NVar 15))].
Definition input_residual := ResourceTripleResidual.ResourceTripleResidual.Input
 (type_leaf head_code)(type_leaf(NVar 0))(type_leaf(NVar 1))(type_leaf(NVar 2))
 (NVar 11)(E.Leaf(NVar 14))(NVar 12)(E.Leaf(NVar 15))(NVar 13)(E.Leaf(NVar 16))
 (E.Leaf(Result(NVar 0)(NVar 5)))(E.Leaf(wrapped(Result(NVar 1)(NVar 7))))
 (E.Leaf(Result(NVar 2)(NVar 9))).
Definition output_residual := ResourceTripleResidual.ResourceTripleResidual.Output
 (type_leaf head_code)(NVar 11)(E.Leaf(NVar 14))(NVar 12)(E.Leaf(wrapped(NVar 15)))
 (NVar 13)(E.Leaf(NVar 16)).
Definition guard_fields := combine(seq 40 14)(map(fun p=>V.Can(E.Eval p))programs).
Definition fields_from d := [(0,BranchingCarrier.BranchingCarrier.C);(1,BranchingCarrier.BranchingCarrier.C);(2,BranchingCarrier.BranchingCarrier.C);(3,BranchingCarrier.BranchingCarrier.C);(4,BranchingCarrier.BranchingCarrier.G(NVar 3));
 (5,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 0)(NVar 0));(6,napps d[NVar 0;NVar 5]);
 (7,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 1)(NVar 1));(8,napps d[NVar 1;NVar 7]);
 (9,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 2)(NVar 2));(10,napps d[NVar 2;NVar 9]);
 (11,E.E);(12,E.E);(13,E.E);(14,V.B);(15,V.B);(16,V.B)]++guard_fields.
Definition fields := fields_from(NClosed diagonal).
Definition conclusion := nArrow(E.Valid output_residual)(E.Valid input_residual).
Definition type_template d := npis(fields_from d)conclusion.
Definition inverse_type := close(type_template(NClosed diagonal))eq_refl.
Definition residual_arguments := programs++map NVar(seq 40 14).
Definition body_from generation validity da db dc project reassemble :=
 let ga:=napps generation[NVar 0;NVar 5;NVar 6] in
 let gb:=napps generation[NVar 1;NVar 7;NVar 8] in
 let gc:=napps generation[NVar 2;NVar 9;NVar 10] in
 let ht:=napps project(residual_arguments++[NVar 199]) in
 let args:=[NVar 0;NVar 1;NVar 2;NVar 3;ga;gb;gc;NVar 4;ht] in
 NLam 199(E.Valid output_residual)
 (napps reassemble(residual_arguments++
 [NLam 198(E.Valid(E.Leaf(wrapped(NVar 15))))(NVar 198);
 napps da args;napps db args;napps dc args;
 napps validity[NVar 0;NVar 5;NVar 6];napps validity[NVar 1;NVar 7;NVar 8];
 napps validity[NVar 2;NVar 9;NVar 10];NVar 199])).
Definition term_template d generation validity da db dc project reassemble :=
 nlams(fields_from d)(body_from generation validity da db dc project reassemble).
Definition open_type : Term nat 1 := match assemble(type_template(NVar 90))[90]with
 |Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted : Typed(ε & diagonal_type)open_type(𝓤 7).
Proof. RkCheck.certify_with 4096. Qed.
Theorem inverse_type_sorted : Typed ε inverse_type(𝓤 7).
Proof.
 eapply(NamedInstantiation.NamedInstantiation.instantiate_closed(type_template(NVar 90))90
 diagonal diagonal_type open_type(𝓤 7));
 [reflexivity|reflexivity|exact diagonal_sorted|exact open_type_sorted].
Qed.
Definition parameters := [(90,NClosed diagonal_type);
 (91,ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.type_template(NVar 90));
 (92,ResourceComparisonDiagonalValidity.ResourceComparisonDiagonalValidity.type_template(NVar 90));
 (93,NClosed(domain_type domain_a));(94,NClosed(domain_type domain_b));(95,NClosed(domain_type domain_c));
 (96,NClosed ResourceTripleResidual.ResourceTripleResidual.head_type);
 (97,NClosed ResourceTripleResidual.ResourceTripleResidual.reassemble_type)].
Definition parameter_values := [diagonal;
 ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation;
 ResourceComparisonDiagonalValidity.ResourceComparisonDiagonalValidity.validity;
 domain domain_a;domain domain_b;domain domain_c;ResourceTripleResidual.ResourceTripleResidual.head;
 ResourceTripleResidual.ResourceTripleResidual.reassemble].
Definition generic_type := close(npis parameters(type_template(NVar 90)))eq_refl.
Definition generic_term := close(nlams parameters(term_template(NVar 90)
 (NVar 91)(NVar 92)(NVar 93)(NVar 94)(NVar 95)(NVar 96)(NVar 97)))eq_refl.
Lemma generic_type_sorted : Typed ε generic_type(𝓤 8).
Proof. RkCheck.certify_with 4096. Qed.
Lemma generic_term_typed : Typed ε generic_term generic_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 8192 _ _ _ 8);
 [constructor|exact generic_type_sorted|]. time vm_compute;reflexivity.
Qed.
Definition parameter_environment := fold_left(fun e xv=>NamedTemplates.NamedTemplates.update e(fst xv)(snd xv))
 (combine(map fst parameters)parameter_values)(NamedTemplates.NamedTemplates.names []).
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters
 (NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment;cbn[map combine fold_left fst snd].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=diagonal_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|exact diagonal_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_type);
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate
 |exact ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonDiagonalValidity.ResourceComparisonDiagonalValidity.validity_type);
 [rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate
 |exact ResourceComparisonDiagonalValidity.ResourceComparisonDiagonalValidity.validity_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=domain_type domain_a);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply domain_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=domain_type domain_b);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply domain_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=domain_type domain_c);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply domain_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceTripleResidual.ResourceTripleResidual.head_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceTripleResidual.ResourceTripleResidual.head_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceTripleResidual.ResourceTripleResidual.reassemble_type);
 [cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceTripleResidual.ResourceTripleResidual.reassemble_typed|].
 constructor.
Qed.
Definition inverse := NamedBeta.NamedBeta.apply_spine generic_term parameter_values.
Theorem inverse_typed : Typed ε inverse inverse_type.
Proof.
 unfold inverse;eapply NamedBeta.NamedBeta.named_spine_application with(body:=type_template(NVar 90))(F:=generic_type);
 [exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate| |exact generic_term_typed].
 unfold parameter_environment,parameters,parameter_values;cbn[map combine fold_left fst snd].
 rewrite !ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.evaluate_update_closed;
 apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
End ResourceTripleInverse.
Print Assumptions ResourceTripleInverse.inverse_typed.
