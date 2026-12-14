(** Both source generations are outputs of the independent analysis-lifting
    traversal. In particular the shifted argument can be reused in a nil
    argument rule. Exact-rank padding is constructed, never cumulativity. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisLift SortedLambdaCheck NamedInstantiation
  NamedBeta ResourceAnalysisDuplicateNative.
Import ListNotations.
Module ResourceAnalysisLiftGenerationCore.
Import CommonCodes Core Structural ResourceAnalysisNative.ResourceAnalysisNative
  ResourceAnalysisLift.ResourceAnalysisLift.

Definition unit11 := close(NPi 900(NSort 10)(nArrow(NVar 900)(NVar 900)))eq_refl.
Definition star11 := close(nlams[(900,NSort 10);(901,NVar 900)](NVar 901))eq_refl.
Theorem unit11_sorted : Typed ε unit11(𝓤 11).
Proof. RkCheck.certify_with 128. Qed.
Theorem star11_typed : Typed ε star11 unit11.
Proof. RkCheck.certify_with 128. Qed.

Definition pick (output:bool)(x y:named) := if output then y else x.
Definition motive output := nlams lift_indices
  (nArrow(NClosed unit11)(NApp(NVar 200)(pick output(NVar 2)(NVar 3)))).
Definition gen_unary t x hx := napps(NVar 205)
  [NClosed(BC.atom t);x;NVar(300+InternalCarrier.InternalCarrier.tag_number t);hx].
Definition gen_binary t x y hx hy := gen_unary t(BC.Node x y)
  (napps(NVar 205)[x;y;hx;hy]).
Definition generation_body output numgen indexgen sourcegen r := match r with
 |constant=>gen_unary TSort(NVar 41)(BC.use_guard
   (napps(numgen)[NVar 41;NVar 44]))
 |variable=>gen_unary TVar(pick output(NVar 41)(NVar 42))(BC.use_guard
   (napps(indexgen)
     [NVar 40;NVar 41;NVar 42;NVar 44]))
 |abstraction=>gen_binary TLam(pick output(NVar 42)(NVar 43))(pick output(NVar 44)(NVar 45))
   (BC.use_guard(napps(sourcegen)
     [NVar 40;NVar 42;NVar 43;NVar 55]))(NApp(NVar 56)(NVar 901))
 |application=>gen_binary TApp(pick output(NVar 41)(NVar 42))(pick output(NVar 43)(NVar 44))
   (NApp(NVar 57)(NVar 901))(NApp(NVar 58)(NVar 901))
 |nil=>BC.use_guard(napps(sourcegen)
   [NVar 40;NVar 41;NVar 42;NVar 43])
 |cons=>NApp(NVar 58)(NVar 901)
 end.
Definition generation_method output trace numgen indexgen sourcegen r := nlams
  (lift_args_from trace(motive output)(motive output)r++[(901,NClosed unit11)])
  (generation_body output numgen indexgen sourcegen r).
Definition inputs_from g := [(0,C)]++lift_indices++
  [(9,napps g(map NVar[0;1;2;3;4;5;6;7;8]))].
Definition type_template g output := npis(inputs_from g)(BC.G(pick output(NVar 2)(NVar 3))).
Definition generation_type arguments output := close(type_template(NClosed(graph arguments))output)
  (ltac:(destruct arguments,output;reflexivity)).
Definition open_type output : Term nat 1 :=
  match assemble(type_template(NVar 94)output)[94]with Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted output : Typed(ε & graph_type)(open_type output)(𝓤 15).
Proof. destruct output;RkCheck.certify_with 1024. Qed.
Theorem generation_type_sorted arguments output : Typed ε(generation_type arguments output)(𝓤 15).
Proof.
  apply(NamedInstantiation.NamedInstantiation.instantiate_closed
    (type_template(NVar 94)output)94(graph arguments)graph_type(open_type output)(𝓤 15)
    (generation_type arguments output)).
  - destruct output;reflexivity.
  - destruct arguments,output;apply NT.close_evaluate.
  - apply graph_sorted.
  - apply open_type_sorted.
Qed.
Definition term_template arguments output trace numgen indexgen sourcegen :=
  nlams(inputs_from(graph_template arguments trace)++BC.gen_fields)
  (napps(NVar 9)([motive output;motive output]++
    map(generation_method output trace numgen indexgen sourcegen)rules++[NClosed star11])).
Definition parameters (output:bool) := [(90,NClosed CMP.trace_type);
  (91,NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_generation_type);
  (92,NClosed(ResourceSourceLiftIndex.ResourceSourceLiftIndex.generation_type(if output then 2 else 1)));
  (93,NClosed(ResourceSourceLift.ResourceSourceLift.generation_type output))].
Definition parameter_values (output:bool) := [CMP.trace;
  ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_generation;
  ResourceSourceLiftIndex.ResourceSourceLiftIndex.generation(if output then 2 else 1);
  ResourceSourceLift.ResourceSourceLift.generation output].
Definition parameter_environment output := fold_left(fun e xv=>NT.update e(fst xv)(snd xv))
  (combine(map fst(parameters output))(parameter_values output))(NT.names []).
Definition generic_type arguments output := close(npis(parameters output)
  (type_template(graph_template arguments(NVar 90))output))
  (ltac:(destruct arguments,output;reflexivity)).
Definition generic_term arguments output := close(nlams(parameters output)
  (term_template arguments output(NVar 90)(NVar 91)(NVar 92)(NVar 93)))
  (ltac:(destruct arguments,output;reflexivity)).
Lemma generic_type_sorted arguments output : Typed ε(generic_type arguments output)(𝓤 15).
Proof. destruct arguments,output;RkCheck.certify_with 4096. Qed.
Lemma generic_term_typed arguments output : Typed ε(generic_term arguments output)(generic_type arguments output).
Proof.
  apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 8192 _ _ _ 15);
    [constructor|apply generic_type_sorted|].
  destruct arguments,output;time vm_compute;reflexivity.
Qed.
End ResourceAnalysisLiftGenerationCore.
Print Assumptions ResourceAnalysisLiftGenerationCore.generic_type_sorted.
Print Assumptions ResourceAnalysisLiftGenerationCore.generic_term_typed.
