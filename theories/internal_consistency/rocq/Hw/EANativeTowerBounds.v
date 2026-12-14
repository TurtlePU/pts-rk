(** A bounded induction for monotonicity of the actual reverse-coded tower.
    Its predicate quantifies only over a field value bounded by the code. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EANativeInduction EANativeModelLaws EANativeOrder EANativeCodingSyntax
  EANativeCodingAlgebra EANativeFieldSemantics EANativeFields
  EANativeTowerSemantics.
Import ListNotations.
Unset Implicit Arguments.

Definition ent_field_below M c w r i := forall x,
  er_order M x c -> ean_field M c w i x -> er_order M x r.

Definition ent_field_below_formula c w r i :=
  bounded_forall c
    (Imp (field_formula (ren_term S c) (ren_term S w) (ren_term S i) (Var 0))
      (le (Var 0) (ren_term S r))).

Definition ent_field_bound_predicate :=
  Imp (le (Var 0) (Var 4))
    (ent_field_below_formula (Var 1) (Var 2) (Var 3) (Var 0)).

Lemma ent_field_bound_delta0 : delta0b TEA ent_field_bound_predicate = true.
Proof. reflexivity. Qed.

Section TowerBounds.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ent_field_below_denote rho tc tw tr ti c w r i :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tr r -> er_term_denote M rho ti i ->
  (er_formula_denote M rho (ent_field_below_formula tc tw tr ti) <->
    ent_field_below M c w r i).
Proof.
  intros Hc Hw Hr Hi. unfold ent_field_below_formula, ent_field_below.
  rewrite (enc_bounded_forall_denote M A rho tc _ c Hc).
  assert (E : forall x,
    er_formula_denote M (er_extend M x rho)
      (Imp (field_formula (ren_term S tc) (ren_term S tw) (ren_term S ti) (Var 0))
        (le (Var 0) (ren_term S tr))) <->
    (ean_field M c w i x -> er_order M x r)).
  { intro x. change ((er_formula_denote M (er_extend M x rho)
      (field_formula (ren_term S tc) (ren_term S tw) (ren_term S ti) (Var 0)) ->
      er_formula_denote M (er_extend M x rho) (le (Var 0) (ren_term S tr))) <->
      (ean_field M c w i x -> er_order M x r)).
    rewrite (ean_field_denote M classic A _ _ _ _ _ c w i x
      (proj2 (enc_term_lift M rho tc x c) Hc)
      (proj2 (enc_term_lift M rho tw x w) Hw)
      (proj2 (enc_term_lift M rho ti x i) Hi) (er_var_eval M A _ 0)),
      (er_le_values M A _ (Var 0) (ren_term S tr) x r
        (er_var_eval M A _ 0) (proj2 (enc_term_lift M rho tr x r) Hr)).
    reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Lemma ent_field_bound_definable c w r n :
  ean_bounded_definable M (fun i => er_order M i n -> ent_field_below M c w r i).
Proof.
  exists ent_field_bound_predicate, (enc_values M [c;w;r;n]).
  split; [exact ent_field_bound_delta0|]. intro i.
  change ((er_formula_denote M (er_extend M i (enc_values M [c;w;r;n]))
      (le (Var 0) (Var 4)) ->
    er_formula_denote M (er_extend M i (enc_values M [c;w;r;n]))
      (ent_field_below_formula (Var 1) (Var 2) (Var 3) (Var 0))) <->
    (er_order M i n -> ent_field_below M c w r i)).
  rewrite (ean_le_variables M A),
    (ent_field_below_denote _ (Var 1) (Var 2) (Var 3) (Var 0) c w r i
      (er_var_eval M A _ 1) (er_var_eval M A _ 2)
      (er_var_eval M A _ 3) (er_var_eval M A _ 0)).
  reflexivity.
Qed.

Theorem ent_edges_field_bound c w n B z r : er_zero M z ->
  ean_field M c w z r -> ent_tower_edges M c w n B ->
  forall i x, er_order M i n -> ean_field M c w i x -> er_order M x r.
Proof.
  intros Hz Hr Hedges.
  assert (H : forall i, er_order M i n -> ent_field_below M c w r i).
  { apply (ean_definable_induction M classic HM
      (fun i => er_order M i n -> ent_field_below M c w r i)).
    - exact (ent_field_bound_definable c w r n).
    - intros zz Hzz _ x _ Hx.
      pose proof (proj1 (ean_field_proper M classic A c c w w zz z x x
        (er_eq_refl M A c) (er_eq_refl M A w)
        (er_zero_unique M A zz z Hzz Hz) (er_eq_refl M A x)) Hx) as Hxz.
      apply (proj2 (er_order_proper M A x r r r
        (ean_field_unique M classic HM c w z x r Hxz Hr) (er_eq_refl M A r))).
      exact (ean_order_reflexive M classic HM r).
    - intros i si Hsi IH Hsin x _ Hx.
      assert (Hin : er_order M i n).
      { exact (ean_order_transitive M classic HM i si n
          (ean_successor_le M classic HM i si Hsi) Hsin). }
      destruct (Hedges i si Hin Hsi Hsin) as [a [b [_ [_ [Ha [Hb Hab]]]]]].
      pose proof (IH Hin b (ean_field_bound M classic HM c w i b Hb) Hb) as Hbr.
      destruct (er_unary_total M A 0 a) as [sa Hsa].
      pose proof (ean_order_transitive M classic HM a sa b
        (ean_successor_le M classic HM a sa Hsa)
        (ean_exponent_index_successor M classic HM a sa b Hsa Hab)) as Hab'.
      apply (proj2 (er_order_proper M A x a r r
        (ean_field_unique M classic HM c w si x a Hx Ha) (er_eq_refl M A r))).
      exact (ean_order_transitive M classic HM a b r Hab' Hbr). }
  intros i x Hin Hx.
  exact (H i Hin x (ean_field_bound M classic HM c w i x Hx) Hx).
Qed.

End TowerBounds.

Print Assumptions ent_field_bound_delta0.
Print Assumptions ent_edges_field_bound.
