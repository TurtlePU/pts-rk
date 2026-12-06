(** Shifting a reverse-coded tower removes its last values and transports
    each remaining edge with its exact index and original state bound. *)
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers
  EANativeModelLaws EANativeTermAlgebra EANativeTermOrder EANativeAdditionOrder
  EANativeFieldSemantics EANativeFields EANativeTowerSemantics.
Unset Implicit Arguments.

Section TowerShift.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ean_add_order_left k a b ka kb : er_addition M k a ka ->
  er_addition M k b kb -> (er_order M ka kb <-> er_order M a b).
Proof.
  intros Ha Hb. pose (rho := erv_values M k a b b).
  pose proof (ent_add_order_left M classic HM rho (Var 0) (Var 1) (Var 2)) as H.
  unfold ent_order in H.
  rewrite (er_le_values M A rho (add (Var 0) (Var 1)) (add (Var 0) (Var 2)) ka kb
    (er_fn2_eval M rho 0 _ _ k a ka (er_var_eval M A rho 0) (er_var_eval M A rho 1) Ha)
    (er_fn2_eval M rho 0 _ _ k b kb (er_var_eval M A rho 0) (er_var_eval M A rho 2) Hb)),
    (er_le_values M A rho (Var 1) (Var 2) a b
      (er_var_eval M A rho 1) (er_var_eval M A rho 2)) in H.
  exact H.
Qed.

Theorem ent_shift_tower_edges c w n B k a wk q : er_addition M k a n ->
  er_multiplication M w k wk -> ean_shift M c wk q ->
  ent_tower_edges M c w n B -> ent_tower_edges M q w a B.
Proof.
  intros Hka Hwk Hq Hedges i si Hi Hsi Hsia.
  destruct (er_binary_total M A 0 k i) as [ki Hki],
    (er_binary_total M A 0 k si) as [ksi Hksi].
  assert (Hkis : er_successor M ki ksi).
  { exact (proj1 (er_add_successor_iff M A (ean_model_base_laws M classic HM)
      k i si ki ksi Hsi Hki) Hksi). }
  destruct (Hedges ki ksi
    (proj2 (ean_add_order_left k i a ki n Hki Hka) Hi) Hkis
    (proj2 (ean_add_order_left k si a ksi n Hksi Hka) Hsia))
    as [x [y [Hx [Hy [Hfx [Hfy He]]]]]].
  exists x,y. split; [exact Hx|]. split; [exact Hy|]. split.
  - exact (proj2 (ean_shift_field_add M classic HM c w k wk q si ksi x Hwk Hksi Hq) Hfx).
  - split; [|exact He].
    exact (proj2 (ean_shift_field_add M classic HM c w k wk q i ki y Hwk Hki Hq) Hfy).
Qed.

End TowerShift.

Print Assumptions ean_add_order_left.
Print Assumptions ent_shift_tower_edges.
