(** Both endpoint operational graphs are folded from the independent lifting
    driver. The public programs take no endpoint graph or target generation
    premise. Closed constructor/helper parameters below are all instantiated
    with separately checked original PTS inhabitants. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisLiftEndpointCore ResourceAnalysisConstructors
 NamedBeta SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisLiftEndpoints.
Import CommonCodes Core Structural ResourceAnalysisNative.ResourceAnalysisNative
 ResourceAnalysisLift.ResourceAnalysisLift.
Import ResourceAnalysisLiftEndpointCore.ResourceAnalysisLiftEndpointCore.
Definition endpoint_type target arguments := close(type_template target arguments
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph true))(NClosed(graph arguments)))
 (ltac:(destruct target,arguments;reflexivity)).
Definition endpoint_open_type target arguments : Term nat 2 :=
 match assemble(type_template target arguments(NVar 91)(NVar 91)(NVar 90))[91;90] with
 Some t=>t |None=>𝓤 0 end.
Definition endpoint_open_context := ε & graph_type &
 lift_closed ResourceAnalysisNative.ResourceAnalysisNative.graph_type.
Lemma endpoint_open_type_sorted target arguments :
 Typed endpoint_open_context(endpoint_open_type target arguments)(𝓤 15).
Proof. destruct target,arguments;RkCheck.certify_with 1024. Qed.
Definition endpoint_filling arguments : Fin 2->closed_term :=
 fin_match(ResourceAnalysisNative.ResourceAnalysisNative.graph arguments)
 (fin_match(graph arguments)(fun i:Fin 0=>match i with end)).
Lemma endpoint_filling_typed arguments : TypedSub endpoint_open_context ε(endpoint_filling arguments).
Proof.
 intro i;dependent elimination i as[fzero|fsucc i].
 - change(Typed ε(ResourceAnalysisNative.ResourceAnalysisNative.graph arguments)
   (replace(endpoint_filling arguments)(lift_closed ResourceAnalysisNative.ResourceAnalysisNative.graph_type))).
   rewrite replace_lift_closed,lift_closed_zero;apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted.
 - dependent elimination i as[fzero|fsucc i];[|dependent elimination i].
   change(Typed ε(graph arguments)(replace(endpoint_filling arguments)(lift_closed graph_type))).
   rewrite replace_lift_closed,lift_closed_zero;apply graph_sorted.
Qed.
Definition endpoint_filled_environment arguments :=
 NT.update(NT.update(NT.names [])90(graph arguments))91(ResourceAnalysisNative.ResourceAnalysisNative.graph arguments).
Lemma endpoint_filling_environment arguments x : endpoint_filled_environment arguments x=
 option_map(replace(endpoint_filling arguments))(NT.names[91;90]x).
Proof.
 unfold endpoint_filled_environment,NT.update,NT.names;cbn[lookup].
 destruct(PeanoNat.Nat.eqb x 91),(PeanoNat.Nat.eqb x 90);reflexivity.
Qed.
Lemma endpoint_type_filling target arguments :
 replace(endpoint_filling arguments)(endpoint_open_type target arguments)=endpoint_type target arguments.
Proof.
 assert(E:NT.evaluate(type_template target arguments(NVar 91)(NVar 91)(NVar 90))
 (endpoint_filled_environment arguments)=Some(replace(endpoint_filling arguments)(endpoint_open_type target arguments))).
 { rewrite(NT.evaluate_replace _ _ _(endpoint_filling arguments)(NT.names[91;90])
   (endpoint_filled_environment arguments)(endpoint_filling_environment arguments)).
   destruct target,arguments;reflexivity. }
 assert(F:NT.evaluate(type_template target arguments(NVar 91)(NVar 91)(NVar 90))
 (endpoint_filled_environment arguments)=Some(endpoint_type target arguments)).
 { unfold endpoint_filled_environment.
   replace(graph arguments)with(@lift_closed 0(graph arguments))by apply lift_closed_zero.
   replace(ResourceAnalysisNative.ResourceAnalysisNative.graph arguments)
    with(@lift_closed 0(ResourceAnalysisNative.ResourceAnalysisNative.graph arguments))by apply lift_closed_zero.
   rewrite <-!NT.evaluate_substitute_named;destruct target,arguments;apply NT.close_evaluate. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym E)F)).
Qed.
Theorem endpoint_type_sorted target arguments : Typed ε(endpoint_type target arguments)(𝓤 15).
Proof.
 pose proof(typing_replace _ _ _(endpoint_open_type_sorted target arguments)
  _ ε(endpoint_filling arguments)(endpoint_filling_typed arguments))as H.
 now rewrite endpoint_type_filling in H.
Qed.
Definition endpoint target arguments := NamedBeta.NamedBeta.apply_spine(generic_term target arguments)parameter_values.
Definition parameter_environment :=
 NT.update(NT.update(NT.update(NT.update(NT.update(NT.update(NT.update
 (NT.update(NT.update(NT.update(NT.update(NT.update(NT.update(NT.update(NT.names [])87 CMP.trace)
 88(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
 89(ResourceAnalysisNative.ResourceAnalysisNative.graph true))
 90(ResourceAnalysisNative.ResourceAnalysisNative.constructor constant))
 91(ResourceAnalysisNative.ResourceAnalysisNative.constructor variable))
 92(ResourceAnalysisNative.ResourceAnalysisNative.constructor abstraction))
 93(ResourceAnalysisNative.ResourceAnalysisNative.constructor application))
 94(ResourceAnalysisNative.ResourceAnalysisNative.constructor nil))
 95(ResourceAnalysisNative.ResourceAnalysisNative.constructor cons))
 96 ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_old)97(ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number 1))98(ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number 2))99(ResourceSourceLift.ResourceSourceLift.generation false))100(ResourceSourceLift.ResourceSourceLift.generation true).
Lemma evaluate_update_closed t x c(e:NT.environment 0) :
 NT.evaluate t(NT.update e x c)=NT.evaluate(NT.substitute_named x c t)e.
Proof. rewrite NT.evaluate_substitute_named,lift_closed_zero;reflexivity. Qed.
Lemma parameter_spine : NamedBeta.NamedBeta.NamedSpine ε parameters(NT.names [])parameter_values parameter_environment.
Proof.
 unfold parameters,parameter_values,parameter_environment;cbn[map rules List.app].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=CMP.trace_type);
 [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply CMP.trace_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.graph_type);
 [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.graph_type);
 [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type constant);
 [rewrite !evaluate_update_closed;apply NT.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type variable);
 [rewrite !evaluate_update_closed;apply NT.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type abstraction);
 [rewrite !evaluate_update_closed;apply NT.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type application);
 [rewrite !evaluate_update_closed;apply NT.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type nil);
 [rewrite !evaluate_update_closed;apply NT.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceAnalysisNative.ResourceAnalysisNative.constructor_type cons);
 [rewrite !evaluate_update_closed;apply NT.close_evaluate|apply ResourceAnalysisConstructors.ResourceAnalysisConstructors.constructor_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_old_type);
 [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|exact ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_old_typed|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number_type 1));
 [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|exact (ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number_typed 1)|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number_type 2));
 [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|exact (ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number_typed 2)|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceSourceLift.ResourceSourceLift.generation_type false));
 [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|exact (ResourceSourceLift.ResourceSourceLift.generation_typed false)|].
 eapply NamedBeta.NamedBeta.named_spine_cons with(U:=(ResourceSourceLift.ResourceSourceLift.generation_type true));
 [cbn[NT.evaluate];rewrite lift_closed_zero;reflexivity|exact (ResourceSourceLift.ResourceSourceLift.generation_typed true)|].
 constructor.
Qed.
Lemma graph_inline arguments n(e:NT.environment n) :
 NT.evaluate(graph_template arguments(NClosed CMP.trace))e=NT.evaluate(NClosed(graph arguments))e.
Proof. destruct arguments;apply NT.evaluate_close. Qed.
Lemma plug_closed x c t : NT.plug x(NClosed c)t=NT.substitute_named x c t.
Proof. induction t;cbn[NT.plug NT.substitute_named];try rewrite IHt1;try rewrite IHt2;reflexivity. Qed.
Lemma type_holes target arguments :
 type_template target arguments
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph true))
 (graph_template arguments(NClosed CMP.trace))=
 NT.plug 101(graph_template arguments(NClosed CMP.trace))
 (type_template target arguments
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph true))(NVar 101)).
Proof. destruct target,arguments;reflexivity. Qed.
Lemma substitute_type (target arguments:bool) :
(NT.substitute_named 87(CMP.trace)
 (NT.substitute_named 88(ResourceAnalysisNative.ResourceAnalysisNative.graph false)
 (NT.substitute_named 89(ResourceAnalysisNative.ResourceAnalysisNative.graph true)
 (NT.substitute_named 90(ResourceAnalysisNative.ResourceAnalysisNative.constructor constant)
 (NT.substitute_named 91(ResourceAnalysisNative.ResourceAnalysisNative.constructor variable)
 (NT.substitute_named 92(ResourceAnalysisNative.ResourceAnalysisNative.constructor abstraction)
 (NT.substitute_named 93(ResourceAnalysisNative.ResourceAnalysisNative.constructor application)
 (NT.substitute_named 94(ResourceAnalysisNative.ResourceAnalysisNative.constructor nil)
 (NT.substitute_named 95(ResourceAnalysisNative.ResourceAnalysisNative.constructor cons)
 (NT.substitute_named 96(ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_old)
 (NT.substitute_named 97(ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number 1)
 (NT.substitute_named 98(ResourceSourceLiftIndex.ResourceSourceLiftIndex.old_number 2)
 (NT.substitute_named 99(ResourceSourceLift.ResourceSourceLift.generation false)
 (NT.substitute_named 100(ResourceSourceLift.ResourceSourceLift.generation true)
 (type_template target arguments(NVar 88)(NVar 89)(graph_template arguments(NVar 87)))))))))))))))))=
 type_template target arguments
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph false))
 (NClosed(ResourceAnalysisNative.ResourceAnalysisNative.graph true))
 (graph_template arguments(NClosed CMP.trace)).
Proof. destruct target,arguments;reflexivity. Qed.
Lemma parameter_type_filling target arguments :
 NT.evaluate(type_template target arguments(NVar 88)(NVar 89)(graph_template arguments(NVar 87)))
 parameter_environment=Some(endpoint_type target arguments).
Proof.
 unfold parameter_environment;rewrite !evaluate_update_closed.
 rewrite substitute_type.
 rewrite type_holes.
 rewrite(NT.plug_congruence _ 101 _ (NClosed(graph arguments))(graph_inline arguments)).
 rewrite plug_closed;destruct target,arguments;apply NT.close_evaluate.
Qed.
Theorem endpoint_typed target arguments : Typed ε(endpoint target arguments)(endpoint_type target arguments).
Proof.
 unfold endpoint;eapply NamedBeta.NamedBeta.named_spine_application;
 [exact parameter_spine|apply NT.close_evaluate|apply parameter_type_filling|apply generic_term_typed].
Qed.
End ResourceAnalysisLiftEndpoints.
Print Assumptions ResourceAnalysisLiftEndpoints.endpoint_typed.

Print Assumptions ResourceAnalysisLiftEndpoints.endpoint_type_sorted.
