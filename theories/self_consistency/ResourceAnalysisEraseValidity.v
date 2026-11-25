(** Actual source-indexed empty-multiset erasure graph construction.
    Erased argument/annotation need raw Gen4 only, never an Analysis proof.
    The five endpoints are shared literal indices. Scope/original typing of
    arbitrary native raw inhabitants is not inferred from the operation graph. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import BranchingCarrier ResourceCarrierBridge InternalBinary
 ResourceContextOperationsNative ResourceAnalysisNative ResourceAnalysisConstructors ResourceAnalysisValidity ResourceAnalysisEraseNative
 ResourceExpressionValidity ResourceResidualTransport NamedTemplates NamedAbstraction SortedLambdaCheck.
Import ListNotations.
Module ResourceAnalysisEraseValidity.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module D := ResourceCarrierBridge.ResourceCarrierBridge.
Module B := InternalBinary.InternalBinary.
Module O := ResourceContextOperationsNative.ResourceContextOperationsNative.
Module N := ResourceAnalysisNative.ResourceAnalysisNative.
Module V := ResourceAnalysisValidity.ResourceAnalysisValidity.
Module NC := ResourceAnalysisConstructors.ResourceAnalysisConstructors.
Module E := ResourceExpressionValidity.ResourceExpressionValidity.
Module R := ResourceResidualTransport.ResourceResidualTransport.
Module T := ResourceTypeAutomatonNative.ResourceTypeAutomatonNative.
Module BV := BranchingCarrierValidity.BranchingCarrierValidity.
Module NT := NamedTemplates.NamedTemplates.
Module NA := NamedAbstraction.NamedAbstraction.
Import ResourceAnalysisEraseNative.ResourceAnalysisEraseNative.
Definition guard_body_with (inverse:bool)cg gg := napps cg
 ((NVar 0::if inverse then target_indices else source_indices)++
  [napps gg(map(fun it=>NVar(fst it))inputs)]).
Definition guard_body inverse := guard_body_with inverse(NClosed(V.guard false))(NClosed(graph inverse)).
Definition guard_type (inverse:bool) := close(npis inputs
 (BV.Can(E.Eval(if inverse then residual else E.Both residual E.True))))
 (ltac:(destruct inverse;reflexivity)).
Definition guard (inverse:bool) := close(nlams inputs(guard_body inverse))
 (ltac:(destruct inverse;reflexivity)).
Theorem guard_type_sorted inverse : Typed ε(guard_type inverse)(𝓤 9).
Proof. destruct inverse;RkCheck.certify_with 2048. Qed.
Definition guard_template inverse := nlams inputs(guard_body_with inverse(NVar 90)(NVar 91)).
Module NB := NamedBeta.NamedBeta.
Module VT := ResourceAnalysisValidityTypes.ResourceAnalysisValidityTypes.
Definition guard_parameters inverse := [(88,NClosed N.graph_type);
 (90,VT.type_template(NVar 88));(91,type_template inverse(NVar 88))].
Definition guard_values inverse := [N.graph false;V.guard false;graph inverse].
Definition generic_guard_type inverse := close(npis(guard_parameters inverse)(NClosed(guard_type inverse)))
 (ltac:(destruct inverse;reflexivity)).
Definition generic_guard inverse := close(nlams(guard_parameters inverse)(guard_template inverse))
 (ltac:(destruct inverse;reflexivity)).
Lemma generic_guard_type_sorted inverse : Typed ε(generic_guard_type inverse)(𝓤 14).
Proof. destruct inverse;RkCheck.certify_with 2048. Qed.
Lemma generic_guard_typed inverse : Typed ε(generic_guard inverse)(generic_guard_type inverse).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 2048(generic_guard inverse)
  ε(generic_guard_type inverse)14);[constructor|apply generic_guard_type_sorted|].
 destruct inverse;time vm_compute;reflexivity.
Qed.
Definition guard_environment inverse := NT.update(NT.update(NT.update(NT.names [])
 88(N.graph false))90(V.guard false))91(graph inverse).
Lemma guard_spine inverse : NB.NamedSpine ε(guard_parameters inverse)(NT.names [])
 (guard_values inverse)(guard_environment inverse).
Proof.
 unfold guard_parameters,guard_values,guard_environment.
 eapply NB.named_spine_cons with(U:=N.graph_type);[reflexivity|apply N.graph_sorted|].
 eapply NB.named_spine_cons with(U:=V.guard_type false).
 - rewrite !evaluate_update_closed;apply NT.close_evaluate.
 - apply V.guard_typed.
 - eapply NB.named_spine_cons with(U:=graph_type inverse).
   + rewrite !evaluate_update_closed;destruct inverse;apply NT.close_evaluate.
   + apply graph_typed.
   + constructor.
Qed.
Lemma guard_environment_filling inverse : NT.evaluate(guard_template inverse)(guard_environment inverse)=Some(guard inverse).
Proof. unfold guard_environment;rewrite !evaluate_update_closed;destruct inverse;apply NT.close_evaluate. Qed.
Theorem guard_typed inverse : Typed ε(guard inverse)(guard_type inverse).
Proof.
 assert(H:Typed ε(NB.apply_spine(generic_guard inverse)(guard_values inverse))(guard_type inverse)).
 { eapply NB.named_spine_application with(body:=NClosed(guard_type inverse))(F:=generic_guard_type inverse);[exact(guard_spine inverse)|apply NT.close_evaluate
   |change(Some(lift_closed(guard_type inverse))=Some(guard_type inverse));rewrite lift_closed_zero;reflexivity
   |apply generic_guard_typed]. }
 eapply subject_reduction';[exact H|constructor|].
 eapply named_spine_steps with(body:=guard_template inverse);[exact(guard_spine inverse)|apply NT.close_evaluate|apply guard_environment_filling].
Qed.
Definition validity_type (inverse:bool) := close(npis inputs
 (if inverse then nArrow(E.Valid residual)(E.Valid(E.Both residual E.True))
 else nArrow(E.Valid(E.Both residual E.True))(E.Valid residual)))
 (ltac:(destruct inverse;reflexivity)).
Definition validity (inverse:bool) := close(nlams inputs(NApp(NClosed(R.erase inverse))residual))
 (ltac:(destruct inverse;reflexivity)).
Theorem validity_type_sorted inverse : Typed ε(validity_type inverse)(𝓤 9).
Proof. destruct inverse;RkCheck.certify_with 4096. Qed.
Theorem validity_typed inverse : Typed ε(validity inverse)(validity_type inverse).
Proof. destruct inverse;RkCheck.certify_with 8192. Qed.
End ResourceAnalysisEraseValidity.
Print Assumptions ResourceAnalysisEraseValidity.guard_typed.
Print Assumptions ResourceAnalysisEraseValidity.validity_typed.
