(** Uniform Boolean rows from original-EA bounded comprehension. The row
    length is a model value; the predicate is an actual guarded Delta0 formula. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativePredecessor EANativeCodingAlgebra EANativeCodingSyntax
  EAAckermannBits EAAckermannExtensionality EAAckermannBounds EAAckermannComprehension
  EAAckermannSyntax.
Import ListNotations.
Unset Implicit Arguments.

Definition ecs_boolean_row M p rho length row :=
  enc_exp_fits M row length /\ forall i,
    (eaa_member M i row <-> ~ er_order M length i /\ er_formula_denote M (er_extend M i rho) p).

Section Rows.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ecs_boolean_row_exists p rho length : delta0b TEA p = true ->
  exists row, ecs_boolean_row M p rho length row.
Proof.
  intro Hp. destruct (er_unary_total M A 1 length) as [e He].
  destruct (ean_predecessor M classic HM e (ean_exponent_nonzero M classic HM length e He)) as [mask Hmask].
  destruct (eaa_subset_comprehension M classic HM p rho mask Hp) as [row [Hrow Hbits]].
  exists row. split.
  - intros e' He' Herow. apply (ean_successor_strict M classic HM mask e Hmask).
    apply (ean_order_transitive M classic HM e row mask); [|exact Hrow].
    exact (proj2 (er_order_proper M A e e' row row
      (er_unary_unique M A 1 length e e' He He') (er_eq_refl M A row)) Herow).
  - intro i. rewrite (Hbits i), (eaa_mask_members M classic HM length e mask He Hmask i).
    reflexivity.
Qed.

Theorem ecs_boolean_row_unique p rho length a b :
  ecs_boolean_row M p rho length a -> ecs_boolean_row M p rho length b -> er_equality M a b.
Proof.
  intros [_ Ha] [_ Hb]. apply (eaa_extensionality M classic HM). intro i.
  now rewrite Ha, Hb.
Qed.

Theorem ecs_boolean_row_bound p rho length row e : er_exponent M length e ->
  ecs_boolean_row M p rho length row -> ~ er_order M e row.
Proof. intros He [H _]. exact (H e He). Qed.

End Rows.

Print Assumptions ecs_boolean_row_exists.
Print Assumptions ecs_boolean_row_unique.
Print Assumptions ecs_boolean_row_bound.
