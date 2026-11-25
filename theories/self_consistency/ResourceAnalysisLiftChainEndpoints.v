(** Analysis transported by an independent chain of zero-cutoff lifts.
    The initial Analysis is supplied separately; the final Analysis is
    constructed by folding the chain with the checked one-step program. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisLiftChainConstructors
 ResourceAnalysisLiftEndpoints NamedBeta NamedInstantiation SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisLiftChainEndpoints.
Import CommonCodes Core Structural ResourceAnalysisLiftChain.ResourceAnalysisLiftChain
 NamedTemplates.NamedTemplates.
Definition A graph u d q a p := napps graph[NVar 0;u;q;d;a;p].
Definition motive graph := nlams indices(nArrow
 (A graph(NVar 2)(NVar 5)(NVar 4)(NVar 7)(NVar 8))
 (A graph(NVar 3)(NVar 6)(NVar 4)(NVar 7)(NVar 8))).
Definition zero_method graph := nlams(zero_args++
 [(70,A graph(NVar 40)(NVar 42)(NVar 41)(NVar 43)(NVar 44))])(NVar 70).
Definition step_method lifting graph operation := nlams(step_args_from lifting(motive graph)++
 [(70,A graph(NVar 42)(NVar 46)(NVar 45)(NVar 49)(NVar 50))])
 (napps operation[NVar 0;Zero;NVar 43;NVar 44;NVar 45;NVar 47;NVar 48;NVar 49;NVar 50;NVar 53]).
Definition inputs_from chain graph := [(0,C)]++indices++
 [(9,napps chain(map NVar[0;1;2;3;4;5;6;7;8]));
  (10,A graph(NVar 2)(NVar 5)(NVar 4)(NVar 7)(NVar 8))].
Definition type_template chain graph := npis(inputs_from chain graph)
 (A graph(NVar 3)(NVar 6)(NVar 4)(NVar 7)(NVar 8)).
Definition endpoint_type := close(type_template(NClosed family)
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false)))eq_refl.
Definition term_template lifting graph operation := nlams(inputs_from(family_template lifting)graph)
 (napps(NVar 9)[motive graph;zero_method graph;step_method lifting graph operation;NVar 10]).
Definition parameters := [(90,NClosed ResourceAnalysisLift.ResourceAnalysisLift.graph_type);
 (91,NClosed ResourceAnalysisNative.ResourceAnalysisNative.graph_type);
 (92,ResourceAnalysisLiftEndpointCore.ResourceAnalysisLiftEndpointCore.type_template
 true false(NVar 91)(NVar 91)(NVar 90))].
Definition parameter_values := [ResourceAnalysisLift.ResourceAnalysisLift.graph false;
 ResourceAnalysisNative.ResourceAnalysisNative.graph false;
 ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint true false].
Definition parameter_environment := update(update(update(names [])
 90(ResourceAnalysisLift.ResourceAnalysisLift.graph false))
 91(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
 92(ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint true false).
Definition generic_type := close(npis parameters(type_template(family_template(NVar 90))(NVar 91)))eq_refl.
Definition generic_term := close(nlams parameters(term_template(NVar 90)(NVar 91)(NVar 92)))eq_refl.
Theorem generic_type_sorted : Typed ε generic_type(𝓤 17).
Proof. RkCheck.certify_with 4096. Qed.
Theorem generic_term_typed : Typed ε generic_term generic_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 generic_term ε generic_type 17).
 - constructor.
 - exact generic_type_sorted.
 - vm_compute;reflexivity.
Qed.
Definition open_type : Term nat 2 := match assemble
 (type_template(NVar 93)(NVar 94))[94;93]
 with Some t=>t|None=>𝓤 0 end.
Definition endpoint_open_context := ε & family_type &
 lift_closed ResourceAnalysisNative.ResourceAnalysisNative.graph_type.
Lemma open_type_sorted : Typed endpoint_open_context open_type(𝓤 17).
Proof. RkCheck.certify_with 1024. Qed.
Definition endpoint_filling : Fin 2->closed_term :=
 fin_match(ResourceAnalysisNative.ResourceAnalysisNative.graph false)
 (fin_match family(fun i:Fin 0=>match i with end)).
Lemma endpoint_filling_typed : TypedSub endpoint_open_context ε endpoint_filling.
Proof.
 intro i;dependent elimination i as[fzero|fsucc i].
 - change(Typed ε(ResourceAnalysisNative.ResourceAnalysisNative.graph false)
   (replace endpoint_filling(lift_closed ResourceAnalysisNative.ResourceAnalysisNative.graph_type))).
   rewrite replace_lift_closed,lift_closed_zero.
   exact(ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted false).
 - dependent elimination i as[fzero|fsucc i];[|dependent elimination i].
   change(Typed ε family(replace endpoint_filling(lift_closed family_type))).
   rewrite replace_lift_closed,lift_closed_zero;exact family_sorted.
Qed.
Definition endpoint_filled_environment := update(update(names [])93 family)94
 (ResourceAnalysisNative.ResourceAnalysisNative.graph false).
Lemma endpoint_filling_environment x : endpoint_filled_environment x=
 option_map(replace endpoint_filling)(names[94;93]x).
Proof.
 unfold endpoint_filled_environment,update,names;cbn[lookup].
 destruct(PeanoNat.Nat.eqb x 94),(PeanoNat.Nat.eqb x 93);reflexivity.
Qed.
Lemma endpoint_type_filling : replace endpoint_filling open_type=endpoint_type.
Proof.
 assert(Hopen:evaluate(type_template(NVar 93)(NVar 94))endpoint_filled_environment=
   Some(replace endpoint_filling open_type)).
 { rewrite(evaluate_replace _ _ _ endpoint_filling(names[94;93])
    endpoint_filled_environment endpoint_filling_environment).
   reflexivity. }
 assert(Hclosed:evaluate(type_template(NVar 93)(NVar 94))endpoint_filled_environment=
   Some endpoint_type).
 { unfold endpoint_filled_environment.
   replace family with(@lift_closed 0 family)by apply lift_closed_zero.
   replace(ResourceAnalysisNative.ResourceAnalysisNative.graph false)
    with(@lift_closed 0(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
    by apply lift_closed_zero.
   rewrite <-!evaluate_substitute_named.
   exact(close_evaluate(type_template(NClosed family)
    (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false)))eq_refl). }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)
  (eq_trans(eq_sym Hopen)Hclosed)).
Qed.
Theorem endpoint_type_sorted : Typed ε endpoint_type(𝓤 17).
Proof.
 pose proof(typing_replace _ _ _ open_type_sorted _ ε endpoint_filling
  endpoint_filling_typed)as H.
 now rewrite endpoint_type_filling in H.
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
 - eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.graph_type).
   + cbn[evaluate];rewrite lift_closed_zero;reflexivity.
   + exact(ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted false).
   + eapply NamedBeta.NamedBeta.named_spine_cons with
     (U:=ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_type true false).
     * rewrite !evaluate_update_closed;apply close_evaluate.
     * exact(ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint_typed true false).
     * constructor.
Qed.
Lemma type_hole (lifting graph:closed_term) :
 type_template(family_template(NClosed lifting))(NClosed graph)=
 plug 93(family_template(NClosed lifting))(type_template(NVar 93)(NClosed graph)).
Proof. reflexivity. Qed.
Lemma substitute_type :
 substitute_named 90(ResourceAnalysisLift.ResourceAnalysisLift.graph false)
 (substitute_named 91(ResourceAnalysisNative.ResourceAnalysisNative.graph false)
 (substitute_named 92(ResourceAnalysisLiftEndpoints.ResourceAnalysisLiftEndpoints.endpoint true false)
 (type_template(family_template(NVar 90))(NVar 91))))=
 type_template(family_template(NClosed(ResourceAnalysisLift.ResourceAnalysisLift.graph false)))
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false)).
Proof. reflexivity. Qed.
Lemma parameter_type_filling : evaluate(type_template(family_template(NVar 90))(NVar 91))
 parameter_environment=Some endpoint_type.
Proof.
 unfold parameter_environment;rewrite !evaluate_update_closed,substitute_type,type_hole.
 rewrite(plug_congruence _ 93 _ (NClosed family)
 ResourceAnalysisLiftChainConstructors.ResourceAnalysisLiftChainConstructors.family_inline).
 rewrite ResourceAnalysisLiftChainConstructors.ResourceAnalysisLiftChainConstructors.plug_closed.
 apply close_evaluate.
Qed.
Definition endpoint := NamedBeta.NamedBeta.apply_spine generic_term parameter_values.
Theorem endpoint_typed : Typed ε endpoint endpoint_type.
Proof.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=parameters)(e:=names [])
 (F:=generic_type)(body:=type_template(family_template(NVar 90))(NVar 91)).
 - exact parameter_spine.
 - exact(close_evaluate(npis parameters(type_template(family_template(NVar 90))(NVar 91)))eq_refl).
 - exact parameter_type_filling.
 - exact generic_term_typed.
Qed.
End ResourceAnalysisLiftChainEndpoints.
Print Assumptions ResourceAnalysisLiftChainEndpoints.endpoint_type_sorted.
Print Assumptions ResourceAnalysisLiftChainEndpoints.endpoint_typed.
