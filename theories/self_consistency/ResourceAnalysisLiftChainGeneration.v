(** Source generation transported by an independent zero-cutoff lifting chain.
    The base generation is an input; final generation is constructed. Padding
    uses a separately inhabited exact-U12 type, never cumulativity. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisLiftChainConstructors
  ResourceAnalysisLiftGeneration NamedBeta NamedInstantiation SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisLiftChainGeneration.
Import CommonCodes Core Structural ResourceAnalysisLiftChain.ResourceAnalysisLiftChain
 NamedTemplates.NamedTemplates.
Definition G := BranchingCarrier.BranchingCarrier.G.
Definition unit12 := close(NPi 900(NSort 11)(nArrow(NVar 900)(NVar 900)))eq_refl.
Definition star12 := close(nlams[(900,NSort 11);(901,NVar 900)](NVar 901))eq_refl.
Theorem unit12_sorted : Typed ε unit12(𝓤 12).
Proof. RkCheck.certify_with 128. Qed.
Theorem star12_typed : Typed ε star12 unit12.
Proof. RkCheck.certify_with 128. Qed.
Definition motive := nlams indices
 (nArrow(NClosed unit12)(nArrow(G(NVar 2))(G(NVar 3)))).
Definition zero_method := nlams(zero_args++[(70,NClosed unit12);(71,G(NVar 40))])(NVar 71).
Definition step_method lifting operation :=
 nlams(step_args_from lifting motive++[(70,NClosed unit12);(71,G(NVar 42))])
  (napps operation[NVar 0;Zero;NVar 43;NVar 44;NVar 45;NVar 47;NVar 48;NVar 49;NVar 50;NVar 53]).
Definition inputs_from chain := [(0,C)]++indices++
 [(9,napps chain(map NVar[0;1;2;3;4;5;6;7;8]));(10,G(NVar 2))].
Definition type_template chain := npis(inputs_from chain)(G(NVar 3)).
Definition generation_type := close(type_template(NClosed family))eq_refl.
Definition term_template lifting operation := nlams(inputs_from(family_template lifting))
 (napps(NVar 9)[motive;zero_method;step_method lifting operation;NClosed star12;NVar 10]).
Definition parameters := [(90,NClosed ResourceAnalysisLift.ResourceAnalysisLift.graph_type);
 (91,ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.type_template(NVar 90)true)].
Definition parameter_values := [ResourceAnalysisLift.ResourceAnalysisLift.graph false;
 ResourceAnalysisLiftGeneration.ResourceAnalysisLiftGeneration.generation false true].
Definition parameter_environment :=
 update(update(names [])90(ResourceAnalysisLift.ResourceAnalysisLift.graph false))91
  (ResourceAnalysisLiftGeneration.ResourceAnalysisLiftGeneration.generation false true).
Definition generic_type := close(npis parameters(type_template(family_template(NVar 90))))eq_refl.
Definition generic_term := close(nlams parameters(term_template(NVar 90)(NVar 91)))eq_refl.
Theorem generic_type_sorted : Typed ε generic_type(𝓤 17).
Proof. RkCheck.certify_with 4096. Qed.
Theorem generic_term_typed : Typed ε generic_term generic_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 generic_term ε generic_type 17).
 - constructor.
 - exact generic_type_sorted.
 - vm_compute;reflexivity.
Qed.
Definition open_type : Term nat 1 :=
 match assemble(type_template(NVar 92))[92]with Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted : Typed(ε & family_type)open_type(𝓤 17).
Proof. RkCheck.certify_with 1024. Qed.
Theorem generation_type_sorted : Typed ε generation_type(𝓤 17).
Proof.
 apply(NamedInstantiation.NamedInstantiation.instantiate_closed
  (type_template(NVar 92))92 family family_type open_type(𝓤 17)generation_type).
 - reflexivity.
 - apply close_evaluate.
 - exact family_sorted.
 - exact open_type_sorted.
Qed.
Lemma evaluate_update_closed t x c(e:environment 0) :
 evaluate t(update e x c)=evaluate(substitute_named x c t)e.
Proof. rewrite evaluate_substitute_named,lift_closed_zero;reflexivity. Qed.
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment.
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisLift.ResourceAnalysisLift.graph_type).
 - cbn[evaluate];rewrite lift_closed_zero;reflexivity.
 - exact(ResourceAnalysisLift.ResourceAnalysisLift.graph_sorted false).
 - eapply NamedBeta.NamedBeta.named_spine_cons with
    (U:=ResourceAnalysisLiftGenerationCore.ResourceAnalysisLiftGenerationCore.generation_type false true).
   + rewrite evaluate_update_closed;apply close_evaluate.
   + exact(ResourceAnalysisLiftGeneration.ResourceAnalysisLiftGeneration.generation_typed false true).
   + constructor.
Qed.
Lemma type_hole (lifting:closed_term) : type_template(family_template(NClosed lifting))=
 plug 92(family_template(NClosed lifting))(type_template(NVar 92)).
Proof. reflexivity. Qed.
Lemma substitute_type :
 substitute_named 90(ResourceAnalysisLift.ResourceAnalysisLift.graph false)
  (substitute_named 91(ResourceAnalysisLiftGeneration.ResourceAnalysisLiftGeneration.generation false true)
   (type_template(family_template(NVar 90))))=
 type_template(family_template(NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false))).
Proof. reflexivity. Qed.
Lemma parameter_type_filling :
 evaluate(type_template(family_template(NVar 90)))parameter_environment=Some generation_type.
Proof.
 unfold parameter_environment;rewrite !evaluate_update_closed,substitute_type,type_hole.
 rewrite(plug_congruence _ 92 _ (NClosed family)
  ResourceAnalysisLiftChainConstructors.ResourceAnalysisLiftChainConstructors.family_inline).
 rewrite ResourceAnalysisLiftChainConstructors.ResourceAnalysisLiftChainConstructors.plug_closed.
 apply close_evaluate.
Qed.
Definition generation := NamedBeta.NamedBeta.apply_spine generic_term parameter_values.
Theorem generation_typed : Typed ε generation generation_type.
Proof.
 eapply NamedBeta.NamedBeta.named_spine_application with
  (fields:=parameters)(e:=names [])(F:=generic_type)
  (body:=type_template(family_template(NVar 90))).
 - exact parameter_spine.
 - exact(close_evaluate (npis parameters(type_template(family_template(NVar 90))))eq_refl).
 - exact parameter_type_filling.
 - exact generic_term_typed.
Qed.
End ResourceAnalysisLiftChainGeneration.
Print Assumptions ResourceAnalysisLiftChainGeneration.unit12_sorted.
Print Assumptions ResourceAnalysisLiftChainGeneration.star12_typed.
Print Assumptions ResourceAnalysisLiftChainGeneration.generation_type_sorted.
Print Assumptions ResourceAnalysisLiftChainGeneration.generation_typed.
