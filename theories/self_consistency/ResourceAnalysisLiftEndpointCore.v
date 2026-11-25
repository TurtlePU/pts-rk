(** Both endpoint operational graphs are folded from the independent lifting
    driver. The public programs take no endpoint graph or target generation
    premise. Closed constructor/helper parameters below are all instantiated
    with separately checked original PTS inhabitants. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisLift ResourceAnalysisConstructors
 NamedBeta SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisLiftEndpointCore.
Import CommonCodes Core Structural ResourceAnalysisNative.ResourceAnalysisNative
 ResourceAnalysisLift.ResourceAnalysisLift.
Definition choose (target:bool) (x y:named) := if target then y else x.
Definition endpoint_indices target (arguments:bool) :=
 if arguments then [choose target(NVar 2)(NVar 3);NVar 4;NVar 5;choose target(NVar 6)(NVar 7);NVar 8]
 else [choose target(NVar 2)(NVar 3);NVar 4;choose target(NVar 5)(NVar 6);NVar 7;NVar 8].
Definition motive target (arguments:bool) g0 g1 := nlams lift_indices
 (napps(if arguments then g1 else g0)(NVar 0::endpoint_indices target arguments)).
Definition method_arguments target (c:rule->named) (h:nat->named) r := match r with
 |constant=>[NVar 41;NVar 42;NVar 43;napps(h 0)[NVar 41;NVar 44];NVar 45]
 |variable=>[choose target(NVar 41)(NVar 42);NVar 43;
   napps(h(if target then 2 else 1))[NVar 40;NVar 41;NVar 42;NVar 44];NVar 45]
 |abstraction=>[choose target(NVar 42)(NVar 43);choose target(NVar 44)(NVar 45);NVar 46;
   choose target(NVar 47)(NVar 48);NVar 49;NVar 50;NVar 51;choose target(NVar 52)(NVar 53);
   napps(h(if target then 4 else 3))[NVar 40;NVar 42;NVar 43;NVar 55];NVar 56;
   choose target(NVar 57)(NVar 58);choose target(NVar 59)(NVar 60)]
 |application=>[choose target(NVar 41)(NVar 42);choose target(NVar 43)(NVar 44);NVar 45;
   choose target(NVar 46)(NVar 47);NVar 48;NVar 49;NVar 50;NVar 51;
   choose target(NVar 52)(NVar 53);NVar 54;choose target(NVar 55)(NVar 56);
   NVar 57;NVar 58;choose target(NVar 59)(NVar 60)]
 |nil=>[choose target(NVar 41)(NVar 42);
   napps(h(if target then 4 else 3))[NVar 40;NVar 41;NVar 42;NVar 43]]
 |cons=>[choose target(NVar 41)(NVar 42);NVar 43;NVar 44;NVar 45;NVar 46;
   choose target(NVar 47)(NVar 48);NVar 49;NVar 50;choose target(NVar 51)(NVar 52);
   NVar 53;choose target(NVar 54)(NVar 55);NVar 56;NVar 57;
   NVar 58;NVar 59;NVar 60;choose target(NVar 61)(NVar 62)]
 end.
Definition endpoint_method trace target g0 g1 c h r :=
 nlams(lift_args_from trace(motive target false g0 g1)(motive target true g0 g1)r)
 (napps(c r)(NVar 0::method_arguments target c h r)).
Definition inputs (arguments:bool) lgraph := [(0,C)]++lift_indices++
 [(9,napps lgraph(map NVar[0;1;2;3;4;5;6;7;8]))].
Definition type_template target arguments g0 g1 lgraph := npis(inputs arguments lgraph)
 (napps(if arguments then g1 else g0)(NVar 0::endpoint_indices target arguments)).
Definition term_template trace target arguments g0 g1 c h := nlams(inputs arguments(graph_template arguments trace))
 (napps(NVar 9)([motive target false g0 g1;motive target true g0 g1]++
   map(endpoint_method trace target g0 g1 c h)rules)).
Definition constructor_domain r := npis([(0,C)]++args_from(NVar 87)
 (NApp(NVar 88)(NVar 0))(NApp(NVar 89)(NVar 0))r)
 (ResourceAnalysisNative.ResourceAnalysisNative.conclusion
   (NApp(NVar 88)(NVar 0))(NApp(NVar 89)(NVar 0))r).
Definition abstract_constructors r := NVar(68+method r).
Definition abstract_helpers i := NVar(96+i).
Definition parameters := [(87,NClosed CMP.trace_type);(88,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type);
 (89,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type)]++
 map(fun r=>(68+method r,constructor_domain r))rules++
 [(96,NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_old_type);(97,NClosed(ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number_type 1));(98,NClosed(ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number_type 2));
 (99,NClosed(ResourceSourceLift.ResourceSourceLift.generation_type false));(100,NClosed(ResourceSourceLift.ResourceSourceLift.generation_type true))].
Definition parameter_values := [CMP.trace;ResourceAnalysisNative.ResourceAnalysisNative.graph false;
 ResourceAnalysisNative.ResourceAnalysisNative.graph true]++
 map ResourceAnalysisNative.ResourceAnalysisNative.constructor rules++
 [ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_old;ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number 1;ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number 2;ResourceSourceLift.ResourceSourceLift.generation false;ResourceSourceLift.ResourceSourceLift.generation true].
Definition generic_type target arguments := close(npis parameters
 (type_template target arguments(NVar 88)(NVar 89)(graph_template arguments(NVar 87))))
 (ltac:(destruct target,arguments;reflexivity)).
Definition generic_term target arguments := close(nlams parameters
 (term_template(NVar 87) target arguments(NVar 88)(NVar 89)abstract_constructors abstract_helpers))
 (ltac:(destruct target,arguments;reflexivity)).
Lemma generic_type_sorted target arguments : Typed ε(generic_type target arguments)(𝓤 15).
Proof.
 destruct target,arguments.
 - time RkCheck.certify_with 4096.
 - time RkCheck.certify_with 4096.
 - time RkCheck.certify_with 4096.
 - time RkCheck.certify_with 4096.
Qed.
Lemma generic_term_typed target arguments : Typed ε(generic_term target arguments)(generic_type target arguments).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096
 (generic_term target arguments)ε(generic_type target arguments)15);
 [constructor|apply generic_type_sorted|].
 destruct target,arguments;time vm_compute;reflexivity.
Qed.
End ResourceAnalysisLiftEndpointCore.
Print Assumptions ResourceAnalysisLiftEndpointCore.generic_term_typed.
