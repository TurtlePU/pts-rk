(** Native constructor assembly for the fixed three-occurrence binder step.
    Every endpoint is built from existing graph constructors; the middle
    source, shifted source and their generations come from the Lift driver. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisTripleNative ResourceAnalysisDuplicateNative
 ResourceComparisonDiagonalTrace ResourceComparisonArrowZip NamedTemplates NamedBeta SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisTripleNativeAssembly.
Import CommonCodes Core Structural StructuralCodes ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.
Definition call c r xs := ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.call_with c r xs.
Definition diagonal_gen ops a z h := napps(ops 13)[a;z;h].
Definition gen_a ops := diagonal_gen ops(NVar 15)(NVar 58)(NVar 59).
Definition gen_b ops := diagonal_gen ops(NVar 16)(NVar 60)(NVar 61).
Definition gen_c ops := diagonal_gen ops(NVar 17)(NVar 62)(NVar 63).
Definition gen_empty_arrow ops a h := ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.gen_arrow ops ResourceContextOperationsNative.ResourceContextOperationsNative.Nil a(NClosed(BranchingCarrier.BranchingCarrier.gen_atom GEmpty))h.
Definition tail_type := ResourceAnalysisNative.ResourceAnalysisNative.ArrowT(one(NVar 17))(NVar 18).
Definition middle_type := ResourceAnalysisNative.ResourceAnalysisNative.ArrowT(one(empty_arrow(NVar 16)))tail_type.
Definition gen_f ops := ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.gen_arrow ops(one(NVar 15))middle_type(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.gen_one ops(NVar 15)(gen_a ops))
 (ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.gen_arrow ops(one(empty_arrow(NVar 16)))tail_type
   (ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.gen_one ops(empty_arrow(NVar 16))(gen_empty_arrow ops(NVar 16)(gen_b ops)))
   (ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.gen_arrow ops(one(NVar 17))(NVar 18)(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.gen_one ops(NVar 17)(gen_c ops))(NVar 39))).
Definition self_trace ops a z h := napps(ops 14)[a;z;h].
Definition middle_source ops := napps(ops 15)middle_arguments.
Definition middle_target ops := napps(ops 16)middle_arguments.
Definition gen_u ops := napps(ops 17)middle_arguments.
Definition gen_upu ops := napps(ops 18)middle_arguments.
Definition wrapped_trace ops x y z b h := napps(ops 19)[x;y;z;b;h].
Definition gen_lambda ops a b ha hb := ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.gen_node ops(ResourceAnalysisNative.ResourceAnalysisNative.Atom TLam)(BranchingCarrier.BranchingCarrier.Node a b)
 (NClosed(BranchingCarrier.BranchingCarrier.gen_atom TLam))(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.gen_node ops a b ha hb).
Definition gen_variable_zero := ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.variable_zero_gen.
Definition gen_variable_one := NClosed(BranchingCarrier.BranchingCarrier.generation4(Pair(Atom TVar)(encode_nat 1))).
Definition gen_middle_body ops := gen_lambda ops variable_zero variable_one gen_variable_zero gen_variable_one.
Definition gen_middle_target ops := gen_lambda ops(NVar 13)(NVar 14)(gen_u ops)(gen_upu ops).
Definition zero_num := ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.zero_num.
Definition one_code := NClosed(BranchingCarrier.BranchingCarrier.quote(encode_nat 1)).
Definition one_num := NClosed(BinaryRealization.BinaryRealization.natural_witness 1).
Definition ctx_nil := ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.ctx_nil.
Definition context1 ops := napps(ops 9)(map NVar[22;23;33;47]).
Definition context2 ops := napps(ops 10)(map NVar[22;23;33;47]).
Definition context3 ops := napps(ops 10)(map NVar[33;25;34;48]).
Definition contextH ops := napps(ops 11)(map NVar[22;32;34;46]).
Definition variable_context a := single ResourceContextOperationsNative.ResourceContextOperationsNative.Zero a.
Definition context_variable ops a := ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.ctx_cons ops ResourceContextOperationsNative.ResourceContextOperationsNative.Zero a ResourceContextOperationsNative.ResourceContextOperationsNative.Nil zero_num ctx_nil.
Definition unit_append ops g hg := ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.right_unit ops g hg.
Definition singleton c source expected proof g actual residual z b hp hn ht ha :=
 ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.singleton_with c source expected proof g actual residual z b hp hn ht ha.
Definition nil_args c source gen := ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.nil_with c source gen.
Definition singleton_residual p b := ResourceExpressionValidity.ResourceExpressionValidity.Both(ResourceExpressionValidity.ResourceExpressionValidity.Both p(ResourceExpressionValidity.ResourceExpressionValidity.Leaf b))ResourceExpressionValidity.ResourceExpressionValidity.True.
Definition ra := singleton_residual(type_leaf(NVar 15))diagonal_result_a.
Definition rb := singleton_residual(type_leaf(NVar 16))wrapped_diagonal_b.
Definition rc := singleton_residual(type_leaf(NVar 17))diagonal_result_c.
Definition body_first_residual := ResourceExpressionValidity.ResourceExpressionValidity.Both(type_leaf ftype)ra.
Definition body_second_residual := ResourceExpressionValidity.ResourceExpressionValidity.Both body_first_residual rb.
Definition body_residual := ResourceExpressionValidity.ResourceExpressionValidity.Both body_second_residual rc.
Definition body_arg c ops a z h ga := singleton c variable_zero a(ResourceAnalysisNative.ResourceAnalysisNative.RVar a)
 (variable_context a)a(type_leaf a)z(ResourceComparisonDiagonal.ResourceComparisonDiagonal.Result a z)
 (call c ResourceAnalysisNative.ResourceAnalysisNative.variable[ResourceContextOperationsNative.ResourceContextOperationsNative.Zero;a;zero_num;ga])
 (nil_args c variable_zero gen_variable_zero)(self_trace ops a z h)
 (unit_append ops(variable_context a)(context_variable ops a)).
Definition inner_bound ops := napps(ops 1)[one_code;NVar 16;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;
 NClosed InternalBinary.InternalBinary.pos_one;NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.bound_nil].
Definition inner_outer ops := napps(ops 2)[one_code;ResourceContextOperationsNative.ResourceContextOperationsNative.Zero;NVar 16;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;
 NClosed InternalBinary.InternalBinary.succ_zero;NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.outer_nil].
Definition inner_lambda c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.abstraction[variable_zero;variable_one;ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 16);
 single one_code(NVar 16);NVar 16;type_leaf(NVar 16);ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;variable_context(NVar 16);
 gen_variable_zero;call c ResourceAnalysisNative.ResourceAnalysisNative.variable[one_code;NVar 16;one_num;gen_b ops];inner_bound ops;inner_outer ops].
Definition middle_body_arg c ops := singleton c middle_body(empty_arrow(NVar 16))(ResourceAnalysisNative.ResourceAnalysisNative.RAbs(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 16)))
 (variable_context(NVar 16))(empty_arrow(NVar 16))(type_leaf(NVar 16))
 (ResourceComparisonArrow.ResourceComparisonArrow.wrapped_zip(NVar 16)(NVar 16)(NVar 60))wrapped_diagonal_b
 (inner_lambda c ops)(nil_args c middle_body(gen_middle_body ops))
 (wrapped_trace ops(NVar 16)(NVar 16)(NVar 60)diagonal_result_b(self_trace ops(NVar 16)(NVar 60)(NVar 61)))
 (unit_append ops(variable_context(NVar 16))(context_variable ops(NVar 16))).
Definition body_first_context := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons(NVar 11)ftype(variable_context(NVar 15)).
Definition body_second_tail := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 15)(variable_context(NVar 16)).
Definition body_second_context := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons(NVar 11)ftype body_second_tail.
Definition body_tail := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 15)(ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 16)(variable_context(NVar 17))).
Definition body_context := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons(NVar 11)ftype body_tail.
Definition body_first_source := ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 11))variable_zero.
Definition body_first_proof := ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype)(one(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 15))).
Definition body_second_source := ResourceAnalysisNative.ResourceAnalysisNative.Apply body_first_source middle_body.
Definition body_second_proof := ResourceAnalysisNative.ResourceAnalysisNative.RApp body_first_proof(one(ResourceAnalysisNative.ResourceAnalysisNative.RAbs(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 16)))).
Definition body_first c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.application[ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 11);variable_zero;ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype;
 single(NVar 11)ftype;one(NVar 15);middle_type;type_leaf ftype;one(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 15));variable_context(NVar 15);ra;body_first_context;
 call c ResourceAnalysisNative.ResourceAnalysisNative.variable[NVar 11;ftype;NVar 36;gen_f ops];body_arg c ops(NVar 15)(NVar 58)(NVar 59)(gen_a ops);
 ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_cons ops(NVar 11)ftype ResourceContextOperationsNative.ResourceContextOperationsNative.Nil(variable_context(NVar 15))(variable_context(NVar 15))(NVar 36)
 (ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_nil ops(variable_context(NVar 15))(context_variable ops(NVar 15)))].
Definition body_second c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.application[body_first_source;middle_body;body_first_proof;body_first_context;
 one(empty_arrow(NVar 16));tail_type;body_first_residual;one(ResourceAnalysisNative.ResourceAnalysisNative.RAbs(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 16)));variable_context(NVar 16);rb;body_second_context;
 body_first c ops;middle_body_arg c ops;
 ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_cons ops(NVar 11)ftype(variable_context(NVar 15))(variable_context(NVar 16))body_second_tail(NVar 36)
 (ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_cons ops ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 15)ResourceContextOperationsNative.ResourceContextOperationsNative.Nil(variable_context(NVar 16))(variable_context(NVar 16))zero_num
  (ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_nil ops(variable_context(NVar 16))(context_variable ops(NVar 16))))].
Definition body_full c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.application[body_second_source;variable_zero;body_second_proof;body_second_context;
 one(NVar 17);NVar 18;body_second_residual;one(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 17));variable_context(NVar 17);rc;body_context;
 body_second c ops;body_arg c ops(NVar 17)(NVar 62)(NVar 63)(gen_c ops);
 ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_cons ops(NVar 11)ftype body_second_tail(variable_context(NVar 17))body_tail(NVar 36)
 (ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_cons ops ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 15)(variable_context(NVar 16))(variable_context(NVar 17))
  (ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 16)(variable_context(NVar 17)))zero_num
  (ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_cons ops ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 16)ResourceContextOperationsNative.ResourceContextOperationsNative.Nil(variable_context(NVar 17))(variable_context(NVar 17))zero_num
   (ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_nil ops(variable_context(NVar 17))(context_variable ops(NVar 17)))))].
Definition body_bound ops := napps(ops 1)[NVar 11;ftype;body_tail;three(NVar 15)(NVar 16)(NVar 17);
 napps(ops 0)[ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 10);ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 11);NVar 37];
 napps(ops 4)[NVar 15;ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 16)(variable_context(NVar 17));ResourceContextOperationsNative.ResourceContextOperationsNative.TypeCons(NVar 16)(one(NVar 17));
 napps(ops 4)[NVar 16;variable_context(NVar 17);one(NVar 17);
 napps(ops 4)[NVar 17;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.bound_nil]]]].
Definition body_outer ops := napps(ops 2)[NVar 11;NVar 10;ftype;body_tail;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;NVar 37;
 napps(ops 5)[NVar 15;ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 16)(variable_context(NVar 17));ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;
 napps(ops 5)[NVar 16;variable_context(NVar 17);ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;
 napps(ops 5)[NVar 17;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.outer_nil]]]].
Definition source_lambda c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.abstraction[NVar 12;raw_body;proof_body;body_context;NVar 18;body_residual;
 three(NVar 15)(NVar 16)(NVar 17);single(NVar 10)ftype;NVar 38;body_full c ops;body_bound ops;body_outer ops].
Definition arg1_residual := singleton_residual(NVar 29)(NVar 50).
Definition arg2_residual := singleton_residual(NVar 30)wrapped_middle.
Definition arg3_residual := singleton_residual(NVar 31)(NVar 56).
Definition arg1 c ops := singleton c(NVar 13)(NVar 15)(NVar 19)(NVar 22)(NVar 26)(NVar 29)(NVar 49)(NVar 50)
 (NVar 40)(nil_args c(NVar 13)(gen_u ops))(NVar 51)(unit_append ops(NVar 22)(context1 ops)).
Definition arg3 c ops := singleton c(NVar 13)(NVar 17)(NVar 21)(NVar 25)(NVar 28)(NVar 31)(NVar 55)(NVar 56)
 (NVar 42)(nil_args c(NVar 13)(gen_u ops))(NVar 57)(unit_append ops(NVar 25)(context3 ops)).
Definition source_tail_residual := ResourceExpressionValidity.ResourceExpressionValidity.Both(ResourceExpressionValidity.ResourceExpressionValidity.Both(NVar 30)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 53)))arg3_residual.
Definition source_args_residual := ResourceExpressionValidity.ResourceExpressionValidity.Both(ResourceExpressionValidity.ResourceExpressionValidity.Both(NVar 29)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 50)))source_tail_residual.
Definition source_tail c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.cons[NVar 13;NVar 16;one(NVar 17);NVar 20;one(NVar 21);NVar 23;NVar 27;NVar 30;
 NVar 25;arg3_residual;NVar 32;NVar 52;NVar 53;middle_source ops;arg3 c ops;NVar 54;NVar 45].
Definition source_args c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.cons[NVar 13;NVar 15;ResourceContextOperationsNative.ResourceContextOperationsNative.TypeCons(NVar 16)(one(NVar 17));NVar 19;ResourceContextOperationsNative.ResourceContextOperationsNative.TypeCons(NVar 20)(one(NVar 21));
 NVar 22;NVar 26;NVar 29;NVar 32;source_tail_residual;NVar 34;NVar 49;NVar 50;NVar 40;source_tail c ops;NVar 51;NVar 46].
Definition source_with c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.application[ResourceAnalysisNative.ResourceAnalysisNative.Lambda(NVar 12)raw_body;NVar 13;ResourceAnalysisNative.ResourceAnalysisNative.RAbs proof_body;single(NVar 10)ftype;
 three(NVar 15)(NVar 16)(NVar 17);NVar 18;body_residual;three(NVar 19)(NVar 20)(NVar 21);NVar 34;source_args_residual;result_context;
 source_lambda c ops;source_args c ops;
 ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_cons ops(NVar 10)ftype ResourceContextOperationsNative.ResourceContextOperationsNative.Nil(NVar 34)(NVar 34)(NVar 35)(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_nil ops(NVar 34)(contextH ops))].
Definition target_lambda c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.abstraction[NVar 13;NVar 14;NVar 20;NVar 24;NVar 27;NVar 30;
 ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;NVar 23;gen_u ops;middle_target ops;NVar 43;NVar 44].
Definition arg2 c ops := singleton c(ResourceAnalysisNative.ResourceAnalysisNative.Lambda(NVar 13)(NVar 14))(empty_arrow(NVar 16))(ResourceAnalysisNative.ResourceAnalysisNative.RAbs(NVar 20))(NVar 23)(empty_arrow(NVar 27))(NVar 30)
 (ResourceComparisonArrow.ResourceComparisonArrow.wrapped_zip(NVar 27)(NVar 16)(NVar 52))wrapped_middle
 (target_lambda c ops)(nil_args c(ResourceAnalysisNative.ResourceAnalysisNative.Lambda(NVar 13)(NVar 14))(gen_middle_target ops))
 (wrapped_trace ops(NVar 27)(NVar 16)(NVar 52)(NVar 53)(NVar 54))(unit_append ops(NVar 23)(context2 ops)).
Definition target_first_context := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons(NVar 10)ftype(NVar 22).
Definition target_second_context := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons(NVar 10)ftype(NVar 33).
Definition target_first_source := ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 10))(NVar 13).
Definition target_first_proof := ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype)(one(NVar 19)).
Definition target_second_source := ResourceAnalysisNative.ResourceAnalysisNative.Apply target_first_source(ResourceAnalysisNative.ResourceAnalysisNative.Lambda(NVar 13)(NVar 14)).
Definition target_second_proof := ResourceAnalysisNative.ResourceAnalysisNative.RApp target_first_proof(one(ResourceAnalysisNative.ResourceAnalysisNative.RAbs(NVar 20))).
Definition target_first c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.application[ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 10);NVar 13;ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype;single(NVar 10)ftype;one(NVar 15);middle_type;
 type_leaf ftype;one(NVar 19);NVar 22;arg1_residual;target_first_context;
 call c ResourceAnalysisNative.ResourceAnalysisNative.variable[NVar 10;ftype;NVar 35;gen_f ops];arg1 c ops;
 ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_cons ops(NVar 10)ftype ResourceContextOperationsNative.ResourceContextOperationsNative.Nil(NVar 22)(NVar 22)(NVar 35)(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_nil ops(NVar 22)(context1 ops))].
Definition target_second c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.application[target_first_source;ResourceAnalysisNative.ResourceAnalysisNative.Lambda(NVar 13)(NVar 14);target_first_proof;target_first_context;
 one(empty_arrow(NVar 16));tail_type;ResourceExpressionValidity.ResourceExpressionValidity.Both(type_leaf ftype)arg1_residual;one(ResourceAnalysisNative.ResourceAnalysisNative.RAbs(NVar 20));NVar 23;arg2_residual;target_second_context;
 target_first c ops;arg2 c ops;ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_cons ops(NVar 10)ftype(NVar 22)(NVar 23)(NVar 33)(NVar 35)(NVar 47)].
Definition target_with c ops := call c ResourceAnalysisNative.ResourceAnalysisNative.application[target_second_source;NVar 13;target_second_proof;target_second_context;one(NVar 17);NVar 18;
 ResourceExpressionValidity.ResourceExpressionValidity.Both(ResourceExpressionValidity.ResourceExpressionValidity.Both(type_leaf ftype)arg1_residual)arg2_residual;one(NVar 21);NVar 25;arg3_residual;result_context;
 target_second c ops;arg3 c ops;ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.append_cons ops(NVar 10)ftype(NVar 33)(NVar 25)(NVar 34)(NVar 35)(NVar 48)].


Definition operation_value i := match i with
 |13=>ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation|14=>ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace|15=>ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint false false|16=>ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint true false
 |17=>ResourceAnalysisLiftGeneration.ResourceAnalysisLiftGeneration.generation false false|18=>ResourceAnalysisLiftGeneration.ResourceAnalysisLiftGeneration.generation false true|19=>ResourceComparisonArrow.ResourceComparisonArrow.wrap_trace
 |_=>ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.operation_value i end.
Definition operation i := NClosed(operation_value i).
Definition operation_domain i := match i with
 |13=>ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.type_template(NVar 94)
 |14=>ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.type_template(NVar 94)(NVar 93)
 |15=>ResourceAnalysisLiftEndpointCore.ResourceAnalysisLiftEndpointCore.type_template false false(NVar 90)(NVar 91)(NVar 92)
 |16=>ResourceAnalysisLiftEndpointCore.ResourceAnalysisLiftEndpointCore.type_template true false(NVar 90)(NVar 91)(NVar 92)
 |17=>ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.type_template(NVar 92)false|18=>ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.type_template(NVar 92)true
 |19=>ResourceComparisonArrow.ResourceComparisonArrow.type_template(NVar 93)
 |_=>NClosed(ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.operation_type i) end.
Definition operation_type i := match i with
 |13=>ResourceComparisonDiagonalGeneration.ResourceComparisonDiagonalGeneration.generation_type|14=>ResourceComparisonDiagonalTrace.ResourceComparisonDiagonalTrace.comparison_trace_type|15=>ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_type false false|16=>ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_type true false
 |17=>ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.generation_type false false|18=>ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.generation_type false true|19=>ResourceComparisonArrow.ResourceComparisonArrow.wrap_trace_type
 |_=>ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.operation_type i end.
Definition operation_indices := [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19].
Definition constructor_domain r := npis([(0,BranchingCarrier.BranchingCarrier.C)]++ResourceAnalysisNative.ResourceAnalysisNative.args_from(NVar 93)
 (NApp(NVar 90)(NVar 0))(NApp(NVar 91)(NVar 0))r)
 (ResourceAnalysisNative.ResourceAnalysisNative.conclusion(NApp(NVar 90)(NVar 0))(NApp(NVar 91)(NVar 0))r).
Definition abstract_constructors r := match r with
 |ResourceAnalysisNative.ResourceAnalysisNative.variable=>NVar 95|ResourceAnalysisNative.ResourceAnalysisNative.abstraction=>NVar 96|ResourceAnalysisNative.ResourceAnalysisNative.application=>NVar 97|ResourceAnalysisNative.ResourceAnalysisNative.nil=>NVar 98|ResourceAnalysisNative.ResourceAnalysisNative.cons=>NVar 99
 |r=>ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.constructors r end.
Definition abstract_operations i := NVar(100+i).
Definition parameters := [(90,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type);(91,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type);(92,NClosed ResourceAnalysisLift.ResourceAnalysisLift.graph_type);
 (93,NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace_type);(94,NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type);
 (95,constructor_domain ResourceAnalysisNative.ResourceAnalysisNative.variable);(96,constructor_domain ResourceAnalysisNative.ResourceAnalysisNative.abstraction);(97,constructor_domain ResourceAnalysisNative.ResourceAnalysisNative.application);
 (98,constructor_domain ResourceAnalysisNative.ResourceAnalysisNative.nil);(99,constructor_domain ResourceAnalysisNative.ResourceAnalysisNative.cons)]++map(fun i=>(100+i,operation_domain i))operation_indices.
Definition parameter_values := [ResourceAnalysisNative.ResourceAnalysisNative.graph false;ResourceAnalysisNative.ResourceAnalysisNative.graph true;ResourceAnalysisLift.ResourceAnalysisLift.graph false;ResourceComparisonOperations.ResourceComparisonOperations.trace;ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal;
 ResourceAnalysisNative.ResourceAnalysisNative.constructor ResourceAnalysisNative.ResourceAnalysisNative.variable;ResourceAnalysisNative.ResourceAnalysisNative.constructor ResourceAnalysisNative.ResourceAnalysisNative.abstraction;ResourceAnalysisNative.ResourceAnalysisNative.constructor ResourceAnalysisNative.ResourceAnalysisNative.application;ResourceAnalysisNative.ResourceAnalysisNative.constructor ResourceAnalysisNative.ResourceAnalysisNative.nil;ResourceAnalysisNative.ResourceAnalysisNative.constructor ResourceAnalysisNative.ResourceAnalysisNative.cons]++map operation_value operation_indices.
Definition term_template(output:bool) g lift tr diag c ops := nlams(inputs_from g lift tr diag)
 (if output then target_with c ops else source_with c ops).
Definition graph(output:bool) := close(term_template output(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false))
 (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)(NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal)ResourceAnalysisDuplicateNative.ResourceAnalysisDuplicateNative.constructors operation)(ltac:(destruct output;reflexivity)).
Definition generic_type(output:bool) := close(npis parameters(type_template output(NVar 90)(NVar 92)(NVar 93)(NVar 94)))
 (ltac:(destruct output;reflexivity)).
Definition generic_term(output:bool) := close(nlams parameters
 (term_template output(NVar 90)(NVar 92)(NVar 93)(NVar 94)abstract_constructors abstract_operations))
 (ltac:(destruct output;reflexivity)).
End ResourceAnalysisTripleNativeAssembly.
