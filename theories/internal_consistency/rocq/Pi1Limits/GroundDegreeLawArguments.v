(** Install the emitted law terms themselves into the original telescope. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRTelescopeArguments DirectRFiniteCertificates DirectRFiniteTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFiniteData DirectRFiniteDomainPrefix DirectRFiniteSpecialization.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeMembership GroundDegreeHornFields.
Import ListNotations Codes Core Structural TelescopeArguments FiniteTables FiniteData FiniteDomainPrefix FiniteSpecialization.
Unset Implicit Arguments.

Definition codes q := map finish(admissions q)++map(fun H=>finish(horn_term q H))laws.
Lemma head {A B} (R:A->B->Prop) xs y ys:Forall2 R xs(y::ys) ->
 exists x rest,xs=x::rest /\ R x y /\ Forall2 R rest ys.
Proof. inversion 1;subst;eauto 8. Qed.
Lemma empty_list {A B} (R:A->B->Prop) xs:Forall2 R xs [] ->xs=[].
Proof. inversion 1;reflexivity. Qed.
Lemma install q ps:Forall2(Typed ε)ps(annotations q++original q)->
 exists tau, arguments ε law_telescope(data_substitution q)ps tau.
Proof.
 intro rows;cbv beta iota zeta delta [annotations original List.app] in rows.
 do 23 (let x:=fresh "law" in let xs:=fresh "rest" in let w:=fresh "ty" in
 destruct(head _ _ _ _ rows)as [x [xs [-> [w next]]]];clear rows;rename next into rows).
 apply empty_list in rows;subst;eexists;unfold law_telescope.
 apply arguments_cons;[exact ty|].
 apply arguments_cons;[rewrite step_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite addition_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite multiplication_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite reflexivity_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite symmetry_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite transitivity_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite successor_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite addition_congruence_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite multiplication_congruence_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite order_congruence_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite order_reflexivity_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite order_transitivity_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite addition_zero_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite addition_successor_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite multiplication_zero_left_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite multiplication_successor_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite multiplication_zero_right_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite successor_order_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite addition_order_left_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite addition_order_right_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite multiplication_order_left_annotation_specialized;assumption|].
 apply arguments_cons;[rewrite multiplication_order_right_annotation_specialized;assumption|].
 constructor.
Qed.
Theorem issued c:exists tau,arguments ε law_telescope(data_substitution(S c))(codes(S c))tau.
Proof. apply install,Forall2_app;[apply GroundDegreeMembership.rows|apply GroundDegreeHornFields.rows]. Qed.
Theorem specialize c k (G:Ctx nat k) f B :
 Typed G f(lift_closed(data_observation_type B))->
 Typed G(table_apply(table_apply f(map(@lift_closed k)(data_arguments(S c))))
            (map(@lift_closed k)(codes(S c))))(lift_closed(replace(data_substitution(S c)) B)).
Proof.
 intro ty;destruct(issued c)as [tau law].
 rewrite <-(arguments_replace_prefix ε _ _ _ _ law B).
 apply(closed_arguments_application _ _ _ _ law).
 apply(closed_arguments_application _ _ _ _ (data_arguments_typed (S c) ltac:(lia))).
 rewrite empty_replaced,lift_closed_zero;exact ty.
Qed.
Print Assumptions issued.
Print Assumptions specialize.
