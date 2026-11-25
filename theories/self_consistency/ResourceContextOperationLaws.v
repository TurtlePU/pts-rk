(** Native closure laws for the existing ordered context-operation graphs.
    Open the output graph algebra before folding the input witness: every
    induction motive remains at U4. No computed endpoint or graph closure
    theorem is supplied as a premise. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceContextOperationsNative.
Import ListNotations.
Module ResourceContextOperationLaws.
Import CommonCodes Core Structural.
Import ResourceContextOperationsNative.ResourceContextOperationsNative.

Definition right_unit_args := [(0,C);(1,Ctx(NVar 0))].
Definition append_right_unit_type := close(npis right_unit_args
 (App(NVar 0)Nil(NVar 0)))eq_refl.
Definition right_unit_motive := NLam 50 C(AR(NVar 50)Nil(NVar 50)).
Definition right_unit_base := napps(NVar 21)[Nil;NClosed context_nil].
Definition right_unit_step := nlams
 [(60,C);(61,C);(62,C);(63,Num(NVar 60));(64,AR(NVar 62)Nil(NVar 62))]
 (napps(NVar 22)[NVar 60;NVar 61;NVar 62;Nil;NVar 62;NVar 63;NVar 64]).
Definition append_right_unit := close(nlams(right_unit_args++append_fields)
 (napps(NVar 1)[right_unit_motive;right_unit_base;right_unit_step]))eq_refl.
Theorem append_right_unit_type_sorted : Typed ε append_right_unit_type(𝓤 10).
Proof. RkCheck.certify_with 1024. Qed.
Theorem append_right_unit_typed : Typed ε append_right_unit append_right_unit_type.
Proof. RkCheck.certify_with 2048. Qed.

Inductive endpoint := left_endpoint | right_endpoint | result_endpoint.
Definition endpoint_index e := match e with left_endpoint=>0|right_endpoint=>1|result_endpoint=>2 end.
Definition append_context_args := [(0,C);(1,C);(2,C);(3,App(NVar 0)(NVar 1)(NVar 2))].
Definition append_context_type e := close(npis append_context_args(Ctx(NVar(endpoint_index e))))
 (ltac:(destruct e;reflexivity)).
Definition context_projection_motive e := nlams[(50,C);(51,C);(52,C)]
 (NApp(NVar 20)(NVar(50+endpoint_index e))).
Definition context_projection_base e := nlams[(60,C);(61,Ctx(NVar 60))]
 (match e with left_endpoint=>NVar 21|_=>napps(NVar 61)[NVar 20;NVar 21;NVar 22]end).
Definition context_projection_step e := nlams
 [(60,C);(61,C);(62,C);(63,C);(64,C);(65,Num(NVar 60));
  (66,NApp(NVar 20)(NVar(62+endpoint_index e)))]
 (match e with right_endpoint=>NVar 66
 |_=>napps(NVar 22)[NVar 60;NVar 61;NVar(62+endpoint_index e);NVar 65;NVar 66]end).
Definition append_context e := close(nlams(append_context_args++context_fields)
 (napps(NVar 3)[context_projection_motive e;context_projection_base e;context_projection_step e]))
 (ltac:(destruct e;reflexivity)).
Theorem append_context_type_sorted e : Typed ε(append_context_type e)(𝓤 11).
Proof. destruct e;RkCheck.certify_with 1024. Qed.
Theorem append_context_typed e : Typed ε(append_context e)(append_context_type e).
Proof. destruct e;RkCheck.certify_with 2048. Qed.

Definition append_left_context_type := append_context_type left_endpoint.
Definition append_left_context := append_context left_endpoint.
Definition append_right_context_type := append_context_type right_endpoint.
Definition append_right_context := append_context right_endpoint.
Definition append_result_context_type := append_context_type result_endpoint.
Definition append_result_context := append_context result_endpoint.
Theorem append_left_context_type_sorted : Typed ε append_left_context_type(𝓤 11).
Proof. exact(append_context_type_sorted left_endpoint). Qed.
Theorem append_left_context_typed : Typed ε append_left_context append_left_context_type.
Proof. exact(append_context_typed left_endpoint). Qed.
Theorem append_right_context_type_sorted : Typed ε append_right_context_type(𝓤 11).
Proof. exact(append_context_type_sorted right_endpoint). Qed.
Theorem append_right_context_typed : Typed ε append_right_context append_right_context_type.
Proof. exact(append_context_typed right_endpoint). Qed.
Theorem append_result_context_type_sorted : Typed ε append_result_context_type(𝓤 11).
Proof. exact(append_context_type_sorted result_endpoint). Qed.
Theorem append_result_context_typed : Typed ε append_result_context append_result_context_type.
Proof. exact(append_context_typed result_endpoint). Qed.
End ResourceContextOperationLaws.
Print Assumptions ResourceContextOperationLaws.append_right_unit_typed.
Print Assumptions ResourceContextOperationLaws.append_context_typed.
Print Assumptions ResourceContextOperationLaws.append_right_unit_type_sorted.
Print Assumptions ResourceContextOperationLaws.append_context_type_sorted.
