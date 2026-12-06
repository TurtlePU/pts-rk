(** Concrete H truth rows use the independent original-EA Boolean comprehension interface. *)
From Stdlib Require Import Lists.List.
From Hw Require Export EABoundedBooleanRows.
From Hw Require Import EARelationalSemantics EANativeCodingSyntax EACodedSatisfactionRowsSyntax.
Import ListNotations.
Unset Implicit Arguments.
Section Rows.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).

(** The fixed row includes all five original H formula constructors. This
    theorem constructs its truth bits for any supplied child tables; claims
    that those tables interpret a whole parsed proof require their own
    induction and constructor-determinacy proofs. *)
Theorem ecs_truth_row_exists code cap D stride values truths :
  exists row, ecs_boolean_row M ecs_truth_row_template
    (enc_values M [code;cap;D;stride;values;truths]) stride row.
Proof. apply (ecs_boolean_row_exists M classic HM). exact ecs_truth_row_delta0. Qed.

Theorem ecs_truth_row_unique code cap D stride values truths a b :
  ecs_boolean_row M ecs_truth_row_template (enc_values M [code;cap;D;stride;values;truths]) stride a ->
  ecs_boolean_row M ecs_truth_row_template (enc_values M [code;cap;D;stride;values;truths]) stride b ->
  er_equality M a b.
Proof. apply (ecs_boolean_row_unique M classic HM). Qed.

End Rows.
Print Assumptions ecs_truth_row_exists.
Print Assumptions ecs_truth_row_unique.
