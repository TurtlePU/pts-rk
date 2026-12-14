(** Finite native duplication assembly. The two child analyses have the SAME
    source operand and independent proof/type/context/residual operands.
    Four actual comparisons remain literal, including both diagonal programs.
    This constructs endpoints; it does not invert arbitrary graph inhabitants. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Equations Require Import Equations.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier ResourceCarrierBridge InternalBinary
 ResourceContextOperationsNative ResourceContextOperationLaws ResourceAnalysisNative ResourceAnalysisConstructors
 ResourceComparisonOperations ResourceExpressionValidity ResourceTypeAutomatonNative
 ResourceAnalysisEraseNative NamedTemplates NamedBeta SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisDuplicateNative.
Import CommonCodes Core Structural.
Definition one x := ResourceContextOperationsNative.ResourceContextOperationsNative.TypeCons x ResourceContextOperationsNative.ResourceContextOperationsNative.Nil.
Definition two x y := ResourceContextOperationsNative.ResourceContextOperationsNative.TypeCons x(one y).
Definition ftype := ResourceAnalysisNative.ResourceAnalysisNative.ArrowT(one(NVar 14))(ResourceAnalysisNative.ResourceAnalysisNative.ArrowT(one(NVar 15))(NVar 16)).
Definition single i a := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons i a ResourceContextOperationsNative.ResourceContextOperationsNative.Nil.
Definition kcontext := single(NVar 11)ftype.
Definition acontext := single ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 14).
Definition bcontext := single ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 15).
Definition first_context := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons(NVar 11)ftype acontext.
Definition body_context := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons(NVar 11)ftype(ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 14)bcontext).
Definition outer_context := single(NVar 10)ftype.
Definition output_first_context := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons(NVar 10)ftype(NVar 19).
Definition result_context := ResourceContextOperationsNative.ResourceContextOperationsNative.Cons(NVar 10)ftype(NVar 25).
Definition type_leaf t := ResourceExpressionValidity.ResourceExpressionValidity.Leaf(ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.Check true t).
Definition ra := ResourceExpressionValidity.ResourceExpressionValidity.Both(ResourceExpressionValidity.ResourceExpressionValidity.Both(type_leaf(NVar 14))(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 47)))ResourceExpressionValidity.ResourceExpressionValidity.True.
Definition rb := ResourceExpressionValidity.ResourceExpressionValidity.Both(ResourceExpressionValidity.ResourceExpressionValidity.Both(type_leaf(NVar 15))(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 50)))ResourceExpressionValidity.ResourceExpressionValidity.True.
Definition arg1 := ResourceExpressionValidity.ResourceExpressionValidity.Both(NVar 21)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 41)).
Definition arg2 := ResourceExpressionValidity.ResourceExpressionValidity.Both(NVar 24)(ResourceExpressionValidity.ResourceExpressionValidity.Leaf(NVar 44)).
Definition input_residual := ResourceExpressionValidity.ResourceExpressionValidity.Both(ResourceExpressionValidity.ResourceExpressionValidity.Both(ResourceExpressionValidity.ResourceExpressionValidity.Both(type_leaf ftype)ra)rb)
 (ResourceExpressionValidity.ResourceExpressionValidity.Both arg1(ResourceExpressionValidity.ResourceExpressionValidity.Both arg2 ResourceExpressionValidity.ResourceExpressionValidity.True)).
Definition output_residual := ResourceExpressionValidity.ResourceExpressionValidity.Both(ResourceExpressionValidity.ResourceExpressionValidity.Both(type_leaf ftype)(ResourceExpressionValidity.ResourceExpressionValidity.Both arg1 ResourceExpressionValidity.ResourceExpressionValidity.True))(ResourceExpressionValidity.ResourceExpressionValidity.Both arg2 ResourceExpressionValidity.ResourceExpressionValidity.True).
Definition raw_body := ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 11))(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceContextOperationsNative.ResourceContextOperationsNative.Zero))(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceContextOperationsNative.ResourceContextOperationsNative.Zero).
Definition proof_body := ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype)(one(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 14))))(one(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 15))).
Definition source_indices := [ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.Lambda(NVar 12)raw_body)(NVar 13);
 ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RAbs proof_body)(two(NVar 17)(NVar 18));result_context;NVar 16;input_residual].
Definition target_indices := [ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 10))(NVar 13))(NVar 13);
 ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype)(one(NVar 17)))(one(NVar 18));result_context;NVar 16;output_residual].
Definition graph_at_named g m d c t p := napps g[NVar 0;m;d;c;t;p].
Definition inputs_from g trace :=
 [(0,BranchingCarrier.BranchingCarrier.C);(10,BranchingCarrier.BranchingCarrier.C);(11,BranchingCarrier.BranchingCarrier.C);(12,BranchingCarrier.BranchingCarrier.C);(13,BranchingCarrier.BranchingCarrier.C);(14,BranchingCarrier.BranchingCarrier.C);(15,BranchingCarrier.BranchingCarrier.C);(16,BranchingCarrier.BranchingCarrier.C);
  (17,BranchingCarrier.BranchingCarrier.C);(18,BranchingCarrier.BranchingCarrier.C);(19,BranchingCarrier.BranchingCarrier.C);(20,BranchingCarrier.BranchingCarrier.C);(21,ResourceExpressionValidity.ResourceExpressionValidity.E);(22,BranchingCarrier.BranchingCarrier.C);(23,BranchingCarrier.BranchingCarrier.C);(24,ResourceExpressionValidity.ResourceExpressionValidity.E);(25,BranchingCarrier.BranchingCarrier.C);
  (26,ResourceContextOperationsNative.ResourceContextOperationsNative.Num(NVar 10));(27,ResourceContextOperationsNative.ResourceContextOperationsNative.Num(NVar 11));(28,ResourceContextOperationsNative.ResourceContextOperationsNative.Succ(NVar 10)(NVar 11));
  (29,BranchingCarrier.BranchingCarrier.G(NVar 14));(30,BranchingCarrier.BranchingCarrier.G(NVar 15));(31,BranchingCarrier.BranchingCarrier.G(NVar 16));(32,BranchingCarrier.BranchingCarrier.G(NVar 12));(33,BranchingCarrier.BranchingCarrier.G(NVar 13));
  (37,ResourceContextOperationsNative.ResourceContextOperationsNative.App(NVar 19)(NVar 22)(NVar 25));
  (38,graph_at_named g(NVar 13)(NVar 17)(NVar 19)(NVar 20)(NVar 21));
  (39,graph_at_named g(NVar 13)(NVar 18)(NVar 22)(NVar 23)(NVar 24));
  (40,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 20)(NVar 14));(41,GuardedTables.GuardedTables.B);(42,napps trace[NVar 20;NVar 14;NVar 40;NVar 41]);
  (43,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 23)(NVar 15));(44,GuardedTables.GuardedTables.B);(45,napps trace[NVar 23;NVar 15;NVar 43;NVar 44]);
  (46,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 14)(NVar 14));(47,GuardedTables.GuardedTables.B);(48,napps trace[NVar 14;NVar 14;NVar 46;NVar 47]);
  (49,ResourceComparisonOperations.ResourceComparisonOperations.Zip(NVar 15)(NVar 15));(50,GuardedTables.GuardedTables.B);(51,napps trace[NVar 15;NVar 15;NVar 49;NVar 50])].
Definition inputs := inputs_from(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))(NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace).
Definition call_with(c:ResourceAnalysisNative.ResourceAnalysisNative.rule->named)(r:ResourceAnalysisNative.ResourceAnalysisNative.rule)xs := napps(c r)(NVar 0::xs).
Definition constructors r := NClosed(ResourceAnalysisNative.ResourceAnalysisNative.constructor r).
Definition operation i := match i with
 |0=>NClosed InternalBinary.InternalBinary.succ_output_positive|1=>NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.bound_positive
 |2=>NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.outer_successor|3=>NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.append_cons
 |4=>NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.bound_zero|5=>NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.outer_zero|6=>NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.append_nil
 |7=>NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.context_cons|8=>NClosed ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_unit
 |9=>NClosed ResourceContextOperationLaws.ResourceContextOperationLaws.append_left_context|10=>NClosed ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_context
 |11=>NClosed ResourceContextOperationLaws.ResourceContextOperationLaws.append_result_context|_=>NClosed BranchingCarrier.BranchingCarrier.gen_pair end.
Definition gen_node ops x y gx gy := napps(ops 12)[x;y;gx;gy].
Definition gen_cons ops x xs gx gxs := gen_node ops(ResourceAnalysisNative.ResourceAnalysisNative.Atom GExtend)(BranchingCarrier.BranchingCarrier.Node x xs)
 (NClosed(BranchingCarrier.BranchingCarrier.gen_atom GExtend))(gen_node ops x xs gx gxs).
Definition gen_one ops x gx := gen_cons ops x ResourceContextOperationsNative.ResourceContextOperationsNative.Nil gx(NClosed(BranchingCarrier.BranchingCarrier.gen_atom GEmpty)).
Definition gen_arrow ops xs t gxs gt := gen_node ops(ResourceAnalysisNative.ResourceAnalysisNative.Atom TPi)(BranchingCarrier.BranchingCarrier.Node xs t)
 (NClosed(BranchingCarrier.BranchingCarrier.gen_atom TPi))(gen_node ops xs t gxs gt).
Definition gen_f ops := gen_arrow ops(one(NVar 14))(ResourceAnalysisNative.ResourceAnalysisNative.ArrowT(one(NVar 15))(NVar 16))
 (gen_one ops(NVar 14)(NVar 29))
 (gen_arrow ops(one(NVar 15))(NVar 16)(gen_one ops(NVar 15)(NVar 30))(NVar 31)).
Definition zero_num := NClosed(BinaryRealization.BinaryRealization.natural_witness 0).
Definition variable_zero_gen := NClosed(BranchingCarrier.BranchingCarrier.generation4(Pair(Atom TVar)(Atom NZero))).
Definition ctx_cons ops i a g hi hg := napps(ops 7)[i;a;g;hi;hg].
Definition ctx_nil := NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.context_nil.
Definition append_nil ops g hg := napps(ops 6)[g;hg].
Definition append_cons ops i a g d h hi hp := napps(ops 3)[i;a;g;d;h;hi;hp].
Definition context_left ops := napps(ops 9)[NVar 19;NVar 22;NVar 25;NVar 37].
Definition context_right ops := napps(ops 10)[NVar 19;NVar 22;NVar 25;NVar 37].
Definition context_result ops := napps(ops 11)[NVar 19;NVar 22;NVar 25;NVar 37].
Definition right_unit ops g hg := napps(ops 8)[g;hg].
Definition ctx_a ops := ctx_cons ops ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 14)ResourceContextOperationsNative.ResourceContextOperationsNative.Nil zero_num ctx_nil.
Definition ctx_b ops := ctx_cons ops ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 15)ResourceContextOperationsNative.ResourceContextOperationsNative.Nil zero_num ctx_nil.
Definition nil_with c source gen := call_with c ResourceAnalysisNative.ResourceAnalysisNative.nil[source;gen].
Definition singleton_with c source expected proof g actual residual z b hp hn ht ha :=
 call_with c ResourceAnalysisNative.ResourceAnalysisNative.cons[source;expected;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;proof;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;g;actual;residual;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;ResourceExpressionValidity.ResourceExpressionValidity.True;g;z;b;hp;hn;ht;ha].
Definition body_a c ops := singleton_with c(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceContextOperationsNative.ResourceContextOperationsNative.Zero)(NVar 14)(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 14))
 acontext(NVar 14)(type_leaf(NVar 14))(NVar 46)(NVar 47)
 (call_with c ResourceAnalysisNative.ResourceAnalysisNative.variable[ResourceContextOperationsNative.ResourceContextOperationsNative.Zero;NVar 14;zero_num;NVar 29])
 (nil_with c(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceContextOperationsNative.ResourceContextOperationsNative.Zero)variable_zero_gen)(NVar 48)
 (right_unit ops acontext(ctx_a ops)).
Definition body_b c ops := singleton_with c(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceContextOperationsNative.ResourceContextOperationsNative.Zero)(NVar 15)(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 15))
 bcontext(NVar 15)(type_leaf(NVar 15))(NVar 49)(NVar 50)
 (call_with c ResourceAnalysisNative.ResourceAnalysisNative.variable[ResourceContextOperationsNative.ResourceContextOperationsNative.Zero;NVar 15;zero_num;NVar 30])
 (nil_with c(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceContextOperationsNative.ResourceContextOperationsNative.Zero)variable_zero_gen)(NVar 51)
 (right_unit ops bcontext(ctx_b ops)).
Definition body_first c ops := call_with c ResourceAnalysisNative.ResourceAnalysisNative.application
 [ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 11);ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceContextOperationsNative.ResourceContextOperationsNative.Zero;ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype;kcontext;one(NVar 14);
 ResourceAnalysisNative.ResourceAnalysisNative.ArrowT(one(NVar 15))(NVar 16);type_leaf ftype;one(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 14));acontext;ra;first_context;
 call_with c ResourceAnalysisNative.ResourceAnalysisNative.variable[NVar 11;ftype;NVar 27;gen_f ops];body_a c ops;
 append_cons ops(NVar 11)ftype ResourceContextOperationsNative.ResourceContextOperationsNative.Nil acontext acontext(NVar 27)(append_nil ops acontext(ctx_a ops))].
Definition body_with c ops := call_with c ResourceAnalysisNative.ResourceAnalysisNative.application
 [ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 11))(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceContextOperationsNative.ResourceContextOperationsNative.Zero);ResourceAnalysisNative.ResourceAnalysisNative.VariableNode ResourceContextOperationsNative.ResourceContextOperationsNative.Zero;
 ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype)(one(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 14)));first_context;one(NVar 15);NVar 16;
 ResourceExpressionValidity.ResourceExpressionValidity.Both(type_leaf ftype)ra;one(ResourceAnalysisNative.ResourceAnalysisNative.RVar(NVar 15));bcontext;rb;body_context;body_first c ops;body_b c ops;
 append_cons ops(NVar 11)ftype acontext bcontext(ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 14)bcontext)(NVar 27)
 (append_cons ops ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 14)ResourceContextOperationsNative.ResourceContextOperationsNative.Nil bcontext bcontext zero_num(append_nil ops bcontext(ctx_b ops)))].
Definition bound_with ops := napps(ops 1)[NVar 11;ftype;ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 14)bcontext;two(NVar 14)(NVar 15);
 napps(ops 0)[ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 10);ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 11);NVar 28];
 napps(ops 4)[NVar 14;bcontext;one(NVar 15);napps(ops 4)[NVar 15;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.bound_nil]]].
Definition outer_with ops := napps(ops 2)[NVar 11;NVar 10;ftype;ResourceContextOperationsNative.ResourceContextOperationsNative.Cons ResourceContextOperationsNative.ResourceContextOperationsNative.Zero(NVar 14)bcontext;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;NVar 28;
 napps(ops 5)[NVar 14;bcontext;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;napps(ops 5)[NVar 15;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;ResourceContextOperationsNative.ResourceContextOperationsNative.Nil;NClosed ResourceContextOperationsNative.ResourceContextOperationsNative.outer_nil]]].
Definition lambda_with c ops := call_with c ResourceAnalysisNative.ResourceAnalysisNative.abstraction[NVar 12;raw_body;proof_body;body_context;NVar 16;
 ResourceExpressionValidity.ResourceExpressionValidity.Both(ResourceExpressionValidity.ResourceExpressionValidity.Both(type_leaf ftype)ra)rb;two(NVar 14)(NVar 15);outer_context;NVar 32;
 body_with c ops;bound_with ops;outer_with ops].
Definition argument1 c ops := singleton_with c(NVar 13)(NVar 14)(NVar 17)(NVar 19)(NVar 20)(NVar 21)
 (NVar 40)(NVar 41)(NVar 38)(nil_with c(NVar 13)(NVar 33))(NVar 42)
 (right_unit ops(NVar 19)(context_left ops)).
Definition argument2 c ops := singleton_with c(NVar 13)(NVar 15)(NVar 18)(NVar 22)(NVar 23)(NVar 24)
 (NVar 43)(NVar 44)(NVar 39)(nil_with c(NVar 13)(NVar 33))(NVar 45)
 (right_unit ops(NVar 22)(context_right ops)).
Definition arguments_two c ops := call_with c ResourceAnalysisNative.ResourceAnalysisNative.cons[NVar 13;NVar 14;one(NVar 15);NVar 17;one(NVar 18);
 NVar 19;NVar 20;NVar 21;NVar 22;ResourceExpressionValidity.ResourceExpressionValidity.Both arg2 ResourceExpressionValidity.ResourceExpressionValidity.True;NVar 25;NVar 40;NVar 41;NVar 38;
 argument2 c ops;NVar 42;NVar 37].
Definition source_with c ops := call_with c ResourceAnalysisNative.ResourceAnalysisNative.application[ResourceAnalysisNative.ResourceAnalysisNative.Lambda(NVar 12)raw_body;NVar 13;ResourceAnalysisNative.ResourceAnalysisNative.RAbs proof_body;
 outer_context;two(NVar 14)(NVar 15);NVar 16;ResourceExpressionValidity.ResourceExpressionValidity.Both(ResourceExpressionValidity.ResourceExpressionValidity.Both(type_leaf ftype)ra)rb;
 two(NVar 17)(NVar 18);NVar 25;ResourceExpressionValidity.ResourceExpressionValidity.Both arg1(ResourceExpressionValidity.ResourceExpressionValidity.Both arg2 ResourceExpressionValidity.ResourceExpressionValidity.True);result_context;
 lambda_with c ops;arguments_two c ops;
 append_cons ops(NVar 10)ftype ResourceContextOperationsNative.ResourceContextOperationsNative.Nil(NVar 25)(NVar 25)(NVar 26)(append_nil ops(NVar 25)(context_result ops))].
Definition target_first c ops := call_with c ResourceAnalysisNative.ResourceAnalysisNative.application[ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 10);NVar 13;ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype;
 single(NVar 10)ftype;one(NVar 14);ResourceAnalysisNative.ResourceAnalysisNative.ArrowT(one(NVar 15))(NVar 16);type_leaf ftype;
 one(NVar 17);NVar 19;ResourceExpressionValidity.ResourceExpressionValidity.Both arg1 ResourceExpressionValidity.ResourceExpressionValidity.True;output_first_context;
 call_with c ResourceAnalysisNative.ResourceAnalysisNative.variable[NVar 10;ftype;NVar 26;gen_f ops];argument1 c ops;
 append_cons ops(NVar 10)ftype ResourceContextOperationsNative.ResourceContextOperationsNative.Nil(NVar 19)(NVar 19)(NVar 26)(append_nil ops(NVar 19)(context_left ops))].
Definition target_with c ops := call_with c ResourceAnalysisNative.ResourceAnalysisNative.application[ResourceAnalysisNative.ResourceAnalysisNative.Apply(ResourceAnalysisNative.ResourceAnalysisNative.VariableNode(NVar 10))(NVar 13);NVar 13;
 ResourceAnalysisNative.ResourceAnalysisNative.RApp(ResourceAnalysisNative.ResourceAnalysisNative.RVar ftype)(one(NVar 17));output_first_context;one(NVar 15);NVar 16;
 ResourceExpressionValidity.ResourceExpressionValidity.Both(type_leaf ftype)(ResourceExpressionValidity.ResourceExpressionValidity.Both arg1 ResourceExpressionValidity.ResourceExpressionValidity.True);one(NVar 18);NVar 22;ResourceExpressionValidity.ResourceExpressionValidity.Both arg2 ResourceExpressionValidity.ResourceExpressionValidity.True;result_context;
 target_first c ops;argument2 c ops;
 append_cons ops(NVar 10)ftype(NVar 19)(NVar 22)(NVar 25)(NVar 26)(NVar 37)].
Definition graph_type(output:bool) := close(npis inputs(napps(NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
 (NVar 0::if output then target_indices else source_indices)))(ltac:(destruct output;reflexivity)).
Definition graph(output:bool) := close(nlams inputs(if output then target_with constructors operation else source_with constructors operation))
 (ltac:(destruct output;reflexivity)).


Definition type_template(output:bool) g trace := npis(inputs_from g trace)
 (napps g(NVar 0::if output then target_indices else source_indices)).
Definition open_type(output:bool) : Term nat 2 := match assemble(type_template output(NVar 90)(NVar 92))[90;92]with
 |Some t=>t|None=>𝓤 0 end.
Definition open_context := ε & ResourceComparisonOperations.ResourceComparisonOperations.trace_type & lift_closed ResourceAnalysisNative.ResourceAnalysisNative.graph_type.
Definition filling : Fin 2->closed_term := fin_match(ResourceAnalysisNative.ResourceAnalysisNative.graph false)(fin_match ResourceComparisonOperations.ResourceComparisonOperations.trace(fun i:Fin 0=>match i with end)).
Lemma filling_typed : TypedSub open_context ε filling.
Proof.
 intro i;dependent elimination i as[fzero|fsucc i].
 - change(Typed ε(ResourceAnalysisNative.ResourceAnalysisNative.graph false)(replace filling(lift_closed ResourceAnalysisNative.ResourceAnalysisNative.graph_type))).
   rewrite replace_lift_closed,lift_closed_zero;apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted.
 - dependent elimination i as[fzero|fsucc i];[|dependent elimination i].
   change(Typed ε ResourceComparisonOperations.ResourceComparisonOperations.trace(replace filling(lift_closed ResourceComparisonOperations.ResourceComparisonOperations.trace_type))).
   rewrite replace_lift_closed,lift_closed_zero;apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted.
Qed.
Lemma open_type_sorted output : Typed open_context(open_type output)(𝓤 13).
Proof. destruct output;RkCheck.certify_with 4096. Qed.
Definition filled_environment := NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.names [])92(lift_closed ResourceComparisonOperations.ResourceComparisonOperations.trace))90(lift_closed(ResourceAnalysisNative.ResourceAnalysisNative.graph false)).
Lemma filling_environment x : filled_environment x=option_map(replace filling)(NamedTemplates.NamedTemplates.names[90;92]x).
Proof.
 unfold filled_environment,NamedTemplates.NamedTemplates.update,NamedTemplates.NamedTemplates.names;cbn[lookup];rewrite !lift_closed_zero.
 destruct(Nat.eqb x 90),(Nat.eqb x 92);reflexivity.
Qed.
Lemma type_filling output : replace filling(open_type output)=graph_type output.
Proof.
 assert(E:NamedTemplates.NamedTemplates.evaluate(type_template output(NVar 90)(NVar 92))filled_environment=Some(replace filling(open_type output))).
 { rewrite(NamedTemplates.NamedTemplates.evaluate_replace _ _ _ filling(NamedTemplates.NamedTemplates.names[90;92])filled_environment filling_environment).
   destruct output;reflexivity. }
 assert(F:NamedTemplates.NamedTemplates.evaluate(type_template output(NVar 90)(NVar 92))filled_environment=Some(graph_type output)).
 { unfold filled_environment;rewrite <-!NamedTemplates.NamedTemplates.evaluate_substitute_named;destruct output;apply NamedTemplates.NamedTemplates.close_evaluate. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym E)F)).
Qed.
Theorem graph_type_sorted output : Typed ε(graph_type output)(𝓤 13).
Proof.
 pose proof(typing_replace _ _ _(open_type_sorted output)_ ε filling filling_typed)as H.
 exact(eq_rect _ (fun t=>Typed ε t(𝓤 13))H _ (type_filling output)).
Qed.
Definition constructor_domain r := npis([(0,BranchingCarrier.BranchingCarrier.C)]++ResourceAnalysisNative.ResourceAnalysisNative.args_from(NVar 92)
 (NApp(NVar 90)(NVar 0))(NApp(NVar 91)(NVar 0))r)
 (ResourceAnalysisNative.ResourceAnalysisNative.conclusion(NApp(NVar 90)(NVar 0))(NApp(NVar 91)(NVar 0))r).
Definition abstract_constructors r := match r with
 |ResourceAnalysisNative.ResourceAnalysisNative.variable=>NVar 93|ResourceAnalysisNative.ResourceAnalysisNative.abstraction=>NVar 94|ResourceAnalysisNative.ResourceAnalysisNative.application=>NVar 95|ResourceAnalysisNative.ResourceAnalysisNative.nil=>NVar 96|ResourceAnalysisNative.ResourceAnalysisNative.cons=>NVar 97
 |r=>constructors r end.
Definition operation_type i := match i with
 |0=>InternalBinary.InternalBinary.succ_output_positive_type|1=>ResourceContextOperationsNative.ResourceContextOperationsNative.bound_positive_type|2=>ResourceContextOperationsNative.ResourceContextOperationsNative.outer_successor_type
 |3=>ResourceContextOperationsNative.ResourceContextOperationsNative.append_cons_type|4=>ResourceContextOperationsNative.ResourceContextOperationsNative.bound_zero_type|5=>ResourceContextOperationsNative.ResourceContextOperationsNative.outer_zero_type|6=>ResourceContextOperationsNative.ResourceContextOperationsNative.append_nil_type
 |7=>ResourceContextOperationsNative.ResourceContextOperationsNative.context_cons_type|8=>ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_unit_type|9=>ResourceContextOperationLaws.ResourceContextOperationLaws.append_left_context_type
 |10=>ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_context_type|11=>ResourceContextOperationLaws.ResourceContextOperationLaws.append_result_context_type|_=>BranchingCarrier.BranchingCarrier.gen_pair_type end.
Definition operation_value i := match i with
 |0=>InternalBinary.InternalBinary.succ_output_positive|1=>ResourceContextOperationsNative.ResourceContextOperationsNative.bound_positive|2=>ResourceContextOperationsNative.ResourceContextOperationsNative.outer_successor
 |3=>ResourceContextOperationsNative.ResourceContextOperationsNative.append_cons|4=>ResourceContextOperationsNative.ResourceContextOperationsNative.bound_zero|5=>ResourceContextOperationsNative.ResourceContextOperationsNative.outer_zero|6=>ResourceContextOperationsNative.ResourceContextOperationsNative.append_nil
 |7=>ResourceContextOperationsNative.ResourceContextOperationsNative.context_cons|8=>ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_unit|9=>ResourceContextOperationLaws.ResourceContextOperationLaws.append_left_context
 |10=>ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_context|11=>ResourceContextOperationLaws.ResourceContextOperationLaws.append_result_context|_=>BranchingCarrier.BranchingCarrier.gen_pair end.
Definition operation_indices := [0;1;2;3;4;5;6;7;8;9;10;11;12].
Definition parameters := [(90,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type);(91,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type);(92,NClosed ResourceComparisonOperations.ResourceComparisonOperations.trace_type);
 (93,constructor_domain ResourceAnalysisNative.ResourceAnalysisNative.variable);(94,constructor_domain ResourceAnalysisNative.ResourceAnalysisNative.abstraction);
 (95,constructor_domain ResourceAnalysisNative.ResourceAnalysisNative.application);(96,constructor_domain ResourceAnalysisNative.ResourceAnalysisNative.nil);(97,constructor_domain ResourceAnalysisNative.ResourceAnalysisNative.cons)]++
 map(fun i=>(100+i,NClosed(operation_type i)))operation_indices.
Definition parameter_values := [ResourceAnalysisNative.ResourceAnalysisNative.graph false;ResourceAnalysisNative.ResourceAnalysisNative.graph true;ResourceComparisonOperations.ResourceComparisonOperations.trace;ResourceAnalysisNative.ResourceAnalysisNative.constructor ResourceAnalysisNative.ResourceAnalysisNative.variable;
 ResourceAnalysisNative.ResourceAnalysisNative.constructor ResourceAnalysisNative.ResourceAnalysisNative.abstraction;ResourceAnalysisNative.ResourceAnalysisNative.constructor ResourceAnalysisNative.ResourceAnalysisNative.application;ResourceAnalysisNative.ResourceAnalysisNative.constructor ResourceAnalysisNative.ResourceAnalysisNative.nil;ResourceAnalysisNative.ResourceAnalysisNative.constructor ResourceAnalysisNative.ResourceAnalysisNative.cons]++
 map operation_value operation_indices.
Definition abstract_operations i := NVar(100+i).
Definition term_template(output:bool) g trace c ops := nlams(inputs_from g trace)
 (if output then target_with c ops else source_with c ops).
Definition generic_type(output:bool) := close(npis parameters(type_template output(NVar 90)(NVar 92)))
 (ltac:(destruct output;reflexivity)).
Definition generic_term(output:bool) := close(nlams parameters
 (term_template output(NVar 90)(NVar 92)abstract_constructors abstract_operations))
 (ltac:(destruct output;reflexivity)).
Lemma generic_type_sorted output : Typed ε(generic_type output)(𝓤 14).
Proof. destruct output;RkCheck.certify_with 4096. Qed.
Lemma generic_term_typed output : Typed ε(generic_term output)(generic_type output).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096(generic_term output)
 ε(generic_type output)14);[constructor|apply generic_type_sorted|].
 destruct output;time vm_compute;reflexivity.
Qed.
Definition parameter_environment := fold_left(fun e xv=>NamedTemplates.NamedTemplates.update e(fst xv)(snd xv))
 (combine(map fst parameters)parameter_values)(NamedTemplates.NamedTemplates.names []).
Lemma evaluate_update_closed t x c(e:NamedTemplates.NamedTemplates.environment 0) :
 NamedTemplates.NamedTemplates.evaluate t(NamedTemplates.NamedTemplates.update e x c)=NamedTemplates.NamedTemplates.evaluate(NamedTemplates.NamedTemplates.substitute_named x c t)e.
Proof. rewrite NamedTemplates.NamedTemplates.evaluate_substitute_named,lift_closed_zero;reflexivity. Qed.
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NamedTemplates.NamedTemplates.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment,operation_indices;
 cbn[map List.app combine fold_left fst snd Nat.add].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.graph_type);[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.graph_type);[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceComparisonOperations.ResourceComparisonOperations.trace_type);[cbn[NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type ResourceAnalysisNative.ResourceAnalysisNative.variable);[rewrite !evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type ResourceAnalysisNative.ResourceAnalysisNative.abstraction);[rewrite !evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type ResourceAnalysisNative.ResourceAnalysisNative.application);[rewrite !evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type ResourceAnalysisNative.ResourceAnalysisNative.nil);[rewrite !evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type ResourceAnalysisNative.ResourceAnalysisNative.cons);[rewrite !evaluate_update_closed;apply NamedTemplates.NamedTemplates.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=InternalBinary.InternalBinary.succ_output_positive_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply InternalBinary.InternalBinary.succ_output_positive_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.bound_positive_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.bound_positive_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.outer_successor_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.outer_successor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.append_cons_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.append_cons_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.bound_zero_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.bound_zero_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.outer_zero_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.outer_zero_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.append_nil_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.append_nil_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationsNative.ResourceContextOperationsNative.context_cons_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationsNative.ResourceContextOperationsNative.context_cons_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_unit_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_unit_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationLaws.ResourceContextOperationLaws.append_left_context_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationLaws.ResourceContextOperationLaws.append_left_context_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_context_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationLaws.ResourceContextOperationLaws.append_right_context_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceContextOperationLaws.ResourceContextOperationLaws.append_result_context_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceContextOperationLaws.ResourceContextOperationLaws.append_result_context_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=BranchingCarrier.BranchingCarrier.gen_pair_type);[cbn[operation_type NamedTemplates.NamedTemplates.evaluate];rewrite lift_closed_zero;reflexivity|apply BranchingCarrier.BranchingCarrier.gen_pair_typed|].
 constructor.
Qed.
Lemma parameter_type_filling output : NamedTemplates.NamedTemplates.evaluate(type_template output(NVar 90)(NVar 92))parameter_environment=Some(graph_type output).
Proof.
 unfold parameter_environment,parameters,parameter_values,operation_indices;
 cbn[map List.app combine fold_left fst snd Nat.add];rewrite !evaluate_update_closed;
 destruct output;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Lemma parameter_term_filling output : NamedTemplates.NamedTemplates.evaluate
 (term_template output(NVar 90)(NVar 92)abstract_constructors abstract_operations)parameter_environment=Some(graph output).
Proof.
 unfold parameter_environment,parameters,parameter_values,operation_indices;
 cbn[map List.app combine fold_left fst snd Nat.add];rewrite !evaluate_update_closed;
 destruct output;apply NamedTemplates.NamedTemplates.close_evaluate.
Qed.
Theorem graph_typed output : Typed ε(graph output)(graph_type output).
Proof.
 assert(H:Typed ε(NamedBeta.NamedBeta.apply_spine(generic_term output)parameter_values)(graph_type output)).
 { eapply NamedBeta.NamedBeta.named_spine_application;[exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate
   |apply parameter_type_filling|apply generic_term_typed]. }
 eapply subject_reduction';[exact H|constructor|].
 eapply ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.named_spine_steps;
 [exact parameter_spine|apply NamedTemplates.NamedTemplates.close_evaluate|apply parameter_term_filling].
Qed.
End ResourceAnalysisDuplicateNative.
Print Assumptions ResourceAnalysisDuplicateNative.graph_type_sorted.
Print Assumptions ResourceAnalysisDuplicateNative.graph_typed.
