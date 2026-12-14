(** Fixed three-occurrence annotated-binder frame. The middle occurrence is
    independent AnalysisLift evidence. Context and comparison fields are
    operational certificates; no target Analysis, Gen or Valid is stored. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisLiftEndpoints ResourceAnalysisLiftGeneration
 ResourceComparisonDiagonalGeneration ResourceComparisonDiagonalTrace ResourceComparisonArrowZip ResourceTripleResidual.
Import ListNotations.
Module ResourceAnalysisTripleNative.
Import CommonCodes Core Structural StructuralCodes.
Definition one x := ResourceContextOperationsNative.ResourceContextOperationsNative.TypeCons x ResourceContextOperationsNative.ResourceContextOperationsNative.Nil.
Definition three x y z := ResourceContextOperationsNative.ResourceContextOperationsNative.TypeCons x(ResourceContextOperationsNative.ResourceContextOperationsNative.TypeCons y(one z)).
Definition empty_arrow x := ResourceAnalysisNative.ResourceAnalysisNative.ArrowT ResourceContextOperationsNative.ResourceContextOperationsNative.Nil x.
Definition ftype := ResourceAnalysisNative.ResourceAnalysisNative.ArrowT(one(NVar 15))(ResourceAnalysisNative.ResourceAnalysisNative.ArrowT(one(empty_arrow(NVar 16)))(ResourceAnalysisNative.ResourceAnalysisNative.ArrowT(one(NVar 17))(NVar 18))).
Definition single i a := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons i a ResourceContextOperationsNative.ResourceContextOperationsNative.Nil.
Definition type_leaf t := ResourceExpressionValidity.ResourceExpressionValidity.Leaf(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.Check true t).
Definition diagonal_result_a := ResourceComparisonDiagonal.ResourceComparisonDiagonal.Result(NVar 15)(NVar 58).
Definition diagonal_result_b := ResourceComparisonDiagonal.ResourceComparisonDiagonal.Result(NVar 16)(NVar 60).
Definition diagonal_result_c := ResourceComparisonDiagonal.ResourceComparisonDiagonal.Result(NVar 17)(NVar 62).
Definition wrapped_diagonal_b := ResourceComparisonArrow.ResourceComparisonArrow.wrapped_result diagonal_result_b.
Definition wrapped_middle := ResourceComparisonArrow.ResourceComparisonArrow.wrapped_result(NVar 53).
Definition programs := [type_leaf ftype;type_leaf(NVar 15);type_leaf(NVar 16);type_leaf(NVar 17);
 NVar 29;ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 50);NVar 30;ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 53);NVar 31;ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 56);
 ResourceExpressionValidity.ResourceExpressionValidity.Leaf diagonal_result_a;ResourceExpressionValidity.ResourceExpressionValidity.Leaf wrapped_diagonal_b;ResourceExpressionValidity.ResourceExpressionValidity.Leaf diagonal_result_c;ResourceExpressionValidity.ResourceExpressionValidity.Leaf wrapped_middle].
Definition input_residual := ResourceTripleResidual.ResourceTripleResidual.Input(type_leaf ftype)(type_leaf(NVar 15))(type_leaf(NVar 16))(type_leaf(NVar 17))
 (NVar 29)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 50))(NVar 30)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 53))(NVar 31)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 56))
 (ResourceExpressionValidity.ResourceExpressionValidity.Leaf diagonal_result_a)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf wrapped_diagonal_b)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf diagonal_result_c).
Definition output_residual := ResourceTripleResidual.ResourceTripleResidual.Output(type_leaf ftype)(NVar 29)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 50))
 (NVar 30)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf wrapped_middle)(NVar 31)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 56)).
Definition variable_zero := ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceContextOperationsNative.ResourceContextOperationsNative.Zero.
Definition variable_one := ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NClosed(BranchingCarrier.BranchingCarrier.quote(encode_nat 1))).
Definition middle_body := ResourceAnalysisNative.ResourceAnalysisNative.Lambda variable_zero variable_one.
Definition raw_body := ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 11))variable_zero)middle_body)variable_zero.
Definition proof_body := ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype)(one(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 15))))
 (one(ResourceAnalysisNative.ResourceAnalysisNative.RAbs(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 16)))))(one(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 17))).
Definition result_context := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons(NVar 10)ftype(NVar 34).
Definition source_indices := [ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.Lambda(NVar 12)raw_body)(NVar 13);
 ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RAbs proof_body)(three(NVar 19)(NVar 20)(NVar 21));result_context;NVar 18;input_residual].
Definition target_indices := [ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 10))(NVar 13))
 (ResourceAnalysisNative.ResourceAnalysisNative.Lambda(NVar 13)(NVar 14)))(NVar 13);
 ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype)(one(NVar 19)))(one(ResourceAnalysisNative.ResourceAnalysisNative.RAbs(NVar 20))))(one(NVar 21));
 result_context;NVar 18;output_residual].
Definition middle_arguments := [NVar 0;ResourceContextOperationsNative.ResourceContextOperationsNative.Zero;NVar 13;NVar 14;NVar 20;NVar 23;NVar 24;NVar 27;NVar 30;NVar 41].
Definition inputs_from g lift tr diag :=
 [(0,BranchingCarrier.BranchingCarrier.C);(10,BranchingCarrier.BranchingCarrier.C);(11,BranchingCarrier.BranchingCarrier.C);(12,BranchingCarrier.BranchingCarrier.C);(13,BranchingCarrier.BranchingCarrier.C);(14,BranchingCarrier.BranchingCarrier.C);(15,BranchingCarrier.BranchingCarrier.C);(16,BranchingCarrier.BranchingCarrier.C);(17,BranchingCarrier.BranchingCarrier.C);(18,BranchingCarrier.BranchingCarrier.C);
 (19,BranchingCarrier.BranchingCarrier.C);(20,BranchingCarrier.BranchingCarrier.C);(21,BranchingCarrier.BranchingCarrier.C);(22,BranchingCarrier.BranchingCarrier.C);(23,BranchingCarrier.BranchingCarrier.C);(24,BranchingCarrier.BranchingCarrier.C);(25,BranchingCarrier.BranchingCarrier.C);(26,BranchingCarrier.BranchingCarrier.C);(27,BranchingCarrier.BranchingCarrier.C);(28,BranchingCarrier.BranchingCarrier.C);
 (29,ResourceExpressionValidity.ResourceExpressionValidity.E);(30,ResourceExpressionValidity.ResourceExpressionValidity.E);(31,ResourceExpressionValidity.ResourceExpressionValidity.E);(32,BranchingCarrier.BranchingCarrier.C);(33,BranchingCarrier.BranchingCarrier.C);(34,BranchingCarrier.BranchingCarrier.C);
 (35,ResourceContextOperationsNative.ResourceContextOperationsNative.Num(NVar 10));(36,ResourceContextOperationsNative.ResourceContextOperationsNative.Num(NVar 11));(37,ResourceContextOperationsNative.ResourceContextOperationsNative.Succ(NVar 10)(NVar 11));(38,BranchingCarrier.BranchingCarrier.G(NVar 12));(39,BranchingCarrier.BranchingCarrier.G(NVar 18));
 (40,napps g(map NVar[0;13;19;22;26;29]));
 (41,napps lift[NVar 0;ResourceContextOperationsNative.ResourceContextOperationsNative.Zero;NVar 13;NVar 14;NVar 20;NVar 23;NVar 24;NVar 27;NVar 30]);
 (42,napps g(map NVar[0;13;21;25;28;31]));
 (43,ResourceContextOperationsNative.ResourceContextOperationsNative.Bnd(NVar 24)ResourceContextOperationsNative.ResourceContextOperationsNative.Nil);(44,ResourceContextOperationsNative.ResourceContextOperationsNative.Out(NVar 24)(NVar 23));
 (45,ResourceContextOperationsNative.ResourceContextOperationsNative.App(NVar 23)(NVar 25)(NVar 32));(46,ResourceContextOperationsNative.ResourceContextOperationsNative.App(NVar 22)(NVar 32)(NVar 34));
 (47,ResourceContextOperationsNative.ResourceContextOperationsNative.App(NVar 22)(NVar 23)(NVar 33));(48,ResourceContextOperationsNative.ResourceContextOperationsNative.App(NVar 33)(NVar 25)(NVar 34));
 (49,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 26)(NVar 15));(50,GuardedTables.GuardedTables.B);(51,napps tr(map NVar[26;15;49;50]));
 (52,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 27)(NVar 16));(53,GuardedTables.GuardedTables.B);(54,napps tr(map NVar[27;16;52;53]));
 (55,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 28)(NVar 17));(56,GuardedTables.GuardedTables.B);(57,napps tr(map NVar[28;17;55;56]));
 (58,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 15)(NVar 15));(59,napps diag(map NVar[15;58]));
 (60,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 16)(NVar 16));(61,napps diag(map NVar[16;60]));
 (62,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 17)(NVar 17));(63,napps diag(map NVar[17;62]))].
Definition inputs := inputs_from(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false))(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)(NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal).
Definition type_template(output:bool) g lift tr diag := npis(inputs_from g lift tr diag)
 (napps g(NVar 0::if output then target_indices else source_indices)).
Definition graph_type(output:bool) := close(type_template output(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false))
 (NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace)(NClosed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal))(ltac:(destruct output;reflexivity)).
End ResourceAnalysisTripleNative.
