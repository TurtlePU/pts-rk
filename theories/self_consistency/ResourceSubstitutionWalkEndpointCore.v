(** Both Analysis endpoints are constructed by opening their U4 algebra
    before the joint U5 traversal fold. The inhabited C -> C domain pads
    the motive exactly. Selected output uses the independently supplied base
    Analysis through the genuine lift-chain consumer. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceSubstitutionWalk
 ResourceAnalysisLiftChainEndpoints ResourceSourceSubstitutionConsumers
 SortedLambdaCheck NamedBeta.
Import ListNotations.
Module ResourceSubstitutionWalkEndpointCore.
Import CommonCodes Core Structural.
Module W := ResourceSubstitutionWalk.ResourceSubstitutionWalk.
Module N := ResourceAnalysisNative.ResourceAnalysisNative.
Module CE := ResourceAnalysisLiftChainEndpoints.ResourceAnalysisLiftChainEndpoints.
Module SC := ResourceSourceSubstitutionConsumers.ResourceSourceSubstitutionConsumers.
Module NT := NamedTemplates.NamedTemplates.
Definition choose (target:bool) (x y:named) := if target then y else x.
Definition endpoint_indices target (arguments:bool) :=
 if arguments then [choose target(NVar 4)(NVar 5);NVar 13;
   choose target(NVar 6)(NVar 8);choose target(NVar 11)(NVar 12);
   choose target(NVar 14)(NVar 15)]
 else [choose target(NVar 4)(NVar 5);choose target(NVar 6)(NVar 8);
   choose target(NVar 11)(NVar 12);NVar 13;choose target(NVar 14)(NVar 15)].
Definition motive (target arguments:bool) := nlams W.indices(nArrow W.Unit4
 (napps(NVar(if arguments then 21 else 20))(endpoint_indices target arguments))).
Definition invoke h := NApp h W.star4.
Definition number x h := napps(NVar 97)[x;h].
Definition index_number (target:bool) k j i h := napps(NVar(if target then 98 else 99))[k;j;i;h].
Definition generation (target:bool) k v m m' h := napps(NVar(if target then 96 else 95))[k;v;m;m';h].
Definition case_body (target:bool) r := match r with
|W.constant=>napps(NVar 22)[NVar 42;NVar 44;NVar 45;number(NVar 42)(NVar 46);NVar 47]
|W.selected=>if target then N.use(napps(NVar 94)
 [NVar 0;NVar 40;NVar 1;NVar 41;NVar 43;NVar 45;NVar 46;NVar 42;NVar 47;NVar 53;NVar 52])
 else napps(NVar 23)[NVar 40;NVar 42;number(NVar 40)(NVar 48);NVar 49]
|W.other=>napps(NVar 23)[choose target(NVar 42)(NVar 43);NVar 44;
 index_number target(NVar 40)(NVar 43)(NVar 42)(NVar 46);NVar 47]
|W.abstraction=>napps(NVar 24)[choose target(NVar 44)(NVar 45);
 choose target(NVar 46)(NVar 47);choose target(NVar 48)(NVar 49);
 choose target(NVar 53)(NVar 54);NVar 55;choose target(NVar 56)(NVar 57);
 NVar 59;choose target(NVar 60)(NVar 61);
 generation target(NVar 40)(NVar 42)(NVar 44)(NVar 45)(NVar 64);
 invoke(NVar 65);choose target(NVar 66)(NVar 67);choose target(NVar 68)(NVar 69)]
|W.application=>napps(NVar 25)[choose target(NVar 42)(NVar 43);
 choose target(NVar 44)(NVar 45);choose target(NVar 46)(NVar 47);
 choose target(NVar 56)(NVar 57);NVar 58;NVar 59;choose target(NVar 60)(NVar 61);
 choose target(NVar 48)(NVar 49);choose target(NVar 63)(NVar 64);
 choose target(NVar 65)(NVar 66);choose target(NVar 68)(NVar 69);
 invoke(NVar 70);invoke(NVar 71);choose target(NVar 72)(NVar 73)]
|W.nil=>napps(NVar 26)[choose target(NVar 42)(NVar 43);
 generation target(NVar 40)(NVar 41)(NVar 42)(NVar 43)(NVar 45)]
|W.cons=>napps(NVar 27)[choose target(NVar 42)(NVar 43);NVar 44;NVar 45;
 choose target(NVar 46)(NVar 47);choose target(NVar 48)(NVar 49);
 choose target(NVar 56)(NVar 57);NVar 58;choose target(NVar 59)(NVar 60);
 choose target(NVar 62)(NVar 63);choose target(NVar 64)(NVar 65);
 choose target(NVar 67)(NVar 68);NVar 69;NVar 70;invoke(NVar 71);invoke(NVar 72);
 NVar 73;choose target(NVar 74)(NVar 75)]
end.
Definition case target chain trace substitution lifting r := nlams
 (W.args_from chain(N.graph_template false trace)trace substitution lifting
   (motive target false)(motive target true)r++[(301,W.Unit4)])(case_body target r).
Definition inputs graph := W.globals++W.indices++
 [(17,napps graph(map NVar[0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16]))].
Definition type_template target arguments graph analysis := npis(inputs graph)
 (napps analysis(NVar 0::endpoint_indices target arguments)).
Definition graph_template arguments chain trace substitution lifting :=
 W.graph_template arguments chain(N.graph_template false trace)trace substitution lifting.
Definition term_template target arguments chain trace substitution lifting := nlams
 (inputs(graph_template arguments chain trace substitution lifting)++N.fields_from trace)
 (invoke(napps(NVar 17)([motive target false;motive target true]++
 map(case target chain trace substitution lifting)W.rules))).
Definition generation_type_template target substitution := npis
 (W.SS.indices++[(4,napps substitution(map NVar[0;1;2;3]))])
 (W.BC.G(choose target(NVar 2)(NVar 3))).
Definition lifting_type := nArrow W.C(nArrow W.C(nArrow W.C(NSort 12))).
Definition parameters := [(90,NClosed W.LC.family_type);(91,NClosed W.CMP.trace_type);
 (92,NClosed W.SS.substitution_type);(93,lifting_type);
 (94,CE.type_template(NVar 90)(N.graph_template false(NVar 91)));
 (95,generation_type_template false(NVar 92));(96,generation_type_template true(NVar 92));
 (97,NClosed W.B.num_old_type);(98,NClosed(W.IX.old_number_type 1));
 (99,NClosed(W.IX.old_number_type 2))].
Definition body_type target arguments := type_template target arguments
 (graph_template arguments(NVar 90)(NVar 91)(NVar 92)(NVar 93))
 (N.graph_template arguments(NVar 91)).
Definition generic_type target arguments := close(npis parameters(body_type target arguments))
 (ltac:(destruct target,arguments;reflexivity)).
Definition generic_term target arguments := close(nlams parameters
 (term_template target arguments(NVar 90)(NVar 91)(NVar 92)(NVar 93)))
 (ltac:(destruct target,arguments;reflexivity)).
Theorem generic_type_sorted target arguments : Typed ε(generic_type target arguments)(𝓤 19).
Proof. destruct target,arguments;RkCheck.certify_with 8192. Qed.
Theorem generic_term_typed target arguments : Typed ε(generic_term target arguments)(generic_type target arguments).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 8192
  (generic_term target arguments)ε(generic_type target arguments)19);
 [constructor|apply generic_type_sorted|].
 destruct target,arguments.
 - time vm_compute;reflexivity.
 - time vm_compute;reflexivity.
 - time vm_compute;reflexivity.
 - time vm_compute;reflexivity.
Qed.
End ResourceSubstitutionWalkEndpointCore.
Print Assumptions ResourceSubstitutionWalkEndpointCore.generic_type_sorted.
Print Assumptions ResourceSubstitutionWalkEndpointCore.generic_term_typed.
