(** Bounds and unique decomposition for row-major numeric table addresses. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeTermOrder EANativeCodingAlgebra EANativeCodingSyntax
  EANativeQuotient EANativeEvalTactics EACodedSatisfactionAccess.
Import ListNotations.
Unset Implicit Arguments.

Section Addresses.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ecs_address_bound stride code assignment index limit bound :
  ecs_address M stride code assignment index -> er_multiplication M limit stride bound ->
  ~ er_order M stride assignment -> ~ er_order M limit code -> ~ er_order M bound index.
Proof.
  intros [product [Hproduct Hsum]] Hbound Hassignment Hcode.
  pose (rho := enc_values M [code;assignment;stride;limit]).
  pose proof (ent_mul_add_bound M classic HM rho (Var 0) (Var 1) (Var 2) (Var 3)) as H.
  unfold ent_order in H.
  rewrite (er_le_values M A rho (Var 2) (Var 1) stride assignment
    ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_le_values M A rho (Var 3) (Var 0) limit code ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_le_values M A rho (mul (Var 3) (Var 2)) (add (mul (Var 0) (Var 2)) (Var 1)) bound index
      ltac:(enc_eval A) ltac:(enc_eval A)) in H.
  exact (H Hassignment Hcode).
Qed.

Theorem ecs_address_lower stride code assignment index product :
  ecs_address M stride code assignment index -> er_multiplication M code stride product ->
  er_order M product index.
Proof.
  intros [p [Hp Hsum]] Hproduct.
  exact (proj1 (er_order_proper M A p product index index
    (er_binary_unique M A 1 code stride p product Hp Hproduct) (er_eq_refl M A index))
    (ean_add_lower_left M classic HM p assignment index Hsum)).
Qed.

Theorem ecs_child_address_lower stride child parent a b i j :
  ~ er_order M parent child -> ~ er_order M stride a ->
  ecs_address M stride child a i -> ecs_address M stride parent b j -> ~ er_order M j i.
Proof.
  intros Hchild Ha Hi Hj. destruct (er_binary_total M A 1 parent stride) as [p Hp].
  intro Hji. apply (ecs_address_bound stride child a i parent p Hi Hp Ha Hchild).
  exact (ean_order_transitive M classic HM p j i
    (ecs_address_lower stride parent b j p Hj Hp) Hji).
Qed.

Theorem ecs_address_injective stride a b x y index :
  ~ er_order M stride x -> ~ er_order M stride y ->
  ecs_address M stride a x index -> ecs_address M stride b y index ->
  er_equality M a b /\ er_equality M x y.
Proof.
  intros Hx Hy [p [Hp Hsum]] [q [Hq Hsum']].
  pose proof (ean_quotient_unique M classic HM index stride a b
    (ean_decomposition_quotient M classic HM index stride a x p Hp Hsum Hx)
    (ean_decomposition_quotient M classic HM index stride b y q Hq Hsum' Hy)) as Eab.
  split; [exact Eab|].
  assert (Epq : er_equality M p q).
  { apply (er_binary_unique M A 1 b stride p q); [|exact Hq].
    exact (proj1 (er_binary_proper M A 1 a b stride stride p p Eab
      (er_eq_refl M A stride) (er_eq_refl M A p)) Hp). }
  apply (ean_add_cancel_left M classic HM x y p index index Hsum); [|apply er_eq_refl, A].
  exact (proj2 (er_binary_proper M A 0 p q y y index index Epq
    (er_eq_refl M A y) (er_eq_refl M A index)) Hsum').
Qed.

End Addresses.

Print Assumptions ecs_address_bound.
Print Assumptions ecs_child_address_lower.
Print Assumptions ecs_address_injective.
