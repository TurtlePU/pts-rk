(** Native packed-table access and the explicit capacity needed by quantified
    assignment updates. All indices and capacities are model elements. *)
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativeCodingAlgebra
  EANativeFieldSemantics EANativeFields EANativeEvalTactics
  EAAckermannBits EACodedSatisfactionAssignments EACodedSatisfactionRowsSyntax.
Unset Implicit Arguments.

Definition ecs_address M stride code assignment index := exists product,
  er_multiplication M code stride product /\ er_addition M product assignment index.
Definition ecs_value M table D stride code assignment value := exists index,
  ecs_address M stride code assignment index /\ ean_field M table D index value.
Definition ecs_truth M table stride code assignment := exists index,
  ecs_address M stride code assignment index /\ eaa_member M index table.

Section Access.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ecs_sequence_capacity_monotone a D n N : er_order M n N ->
  ean_sequence_bound M a D n -> ean_sequence_bound M a D N.
Proof.
  intros Hn [k [e [Hk [He Hbound]]]].
  destruct (er_binary_total M A 1 D N) as [K HK], (er_unary_total M A 1 K) as [E HE].
  exists K,E. repeat split; try assumption. intro Hbad. apply Hbound.
  apply (ean_order_transitive M classic HM e E a); [|exact Hbad].
  apply (ean_exponent_monotone M classic HM k K e E He HE).
  exact (ean_mul_monotone_right M classic HM n N D k K
    (enf_mul_comm M classic HM D n k Hk) (enf_mul_comm M classic HM D N K HK) Hn).
Qed.

Theorem ecs_push_within a D n sn maxslots k stride x :
  er_successor M n sn -> er_order M sn maxslots ->
  er_multiplication M D maxslots k -> er_exponent M k stride ->
  ecs_assignment M a D n -> ~ er_order M D x ->
  exists b, ~ er_order M stride b /\ ecs_assignment M b D sn /\ ean_prepend M a D x b.
Proof.
  intros Hn Hslots Hk Hstride HA Hx.
  destruct (ecs_push_total M classic HM a D n sn x Hn HA Hx) as [b [Hb Hpush]].
  exists b. split; [|auto].
  apply (proj1 (ean_sequence_bound_capacity M HM b D maxslots k stride Hk Hstride)).
  exact (ecs_sequence_capacity_monotone b D sn maxslots Hslots (proj1 Hb)).
Qed.

Theorem ecs_address_total stride code assignment : exists index, ecs_address M stride code assignment index.
Proof.
  destruct (er_binary_total M A 1 code stride) as [p Hp],
    (er_binary_total M A 0 p assignment) as [i Hi]. exists i,p. auto.
Qed.

Theorem ecs_address_denote rho ts tc ta stride code assignment index :
  er_term_denote M rho ts stride -> er_term_denote M rho tc code ->
  er_term_denote M rho ta assignment ->
  (er_term_denote M rho (ecs_address_term ts tc ta) index <->
   ecs_address M stride code assignment index).
Proof.
  intros Hs Hc Ha. unfold ecs_address_term, ecs_address. split.
  - intros [p [a [Hp [Ha' Hi]]]]. destruct Hp as [c [s [Hc' [Hs' Hp]]]].
    assert (Ep : er_multiplication M code stride p).
    { exact (proj2 (er_binary_proper M A 1 code c stride s p p
        (er_term_unique M A rho tc code c Hc Hc')
        (er_term_unique M A rho ts stride s Hs Hs') (er_eq_refl M A p)) Hp). }
    exists p. split; [exact Ep|].
    exact (proj2 (er_binary_proper M A 0 p p assignment a index index
      (er_eq_refl M A p) (er_term_unique M A rho ta assignment a Ha Ha')
      (er_eq_refl M A index)) Hi).
  - intros [p [Hp Hi]]. apply (er_fn2_eval M rho 0 (mul tc ts) ta p assignment index);
      [|exact Ha|exact Hi]. exact (er_fn2_eval M rho 1 tc ts code stride p Hc Hs Hp).
Qed.

Theorem ecs_address_unique stride code assignment i j :
  ecs_address M stride code assignment i -> ecs_address M stride code assignment j -> er_equality M i j.
Proof.
  intros [p [Hp Hi]] [q [Hq Hj]].
  apply (er_binary_unique M A 0 p assignment i j Hi).
  exact (proj2 (er_binary_proper M A 0 p q assignment assignment j j
    (er_binary_unique M A 1 code stride p q Hp Hq)
    (er_eq_refl M A assignment) (er_eq_refl M A j)) Hj).
Qed.

Theorem ecs_value_at table D stride code assignment value index :
  ecs_address M stride code assignment index ->
  (ecs_value M table D stride code assignment value <-> ean_field M table D index value).
Proof.
  intro Hi. split; [|intro H; exists index; auto]. intros [j [Hj Hfield]].
  exact (proj1 (ean_field_proper M classic A table table D D j index value value
    (er_eq_refl M A table) (er_eq_refl M A D)
    (ecs_address_unique stride code assignment j index Hj Hi) (er_eq_refl M A value)) Hfield).
Qed.

Theorem ecs_truth_at table stride code assignment index :
  ecs_address M stride code assignment index ->
  (ecs_truth M table stride code assignment <-> eaa_member M index table).
Proof.
  intro Hi. split; [|intro H; exists index; auto]. intros [j [Hj Hbit]].
  exact (proj1 (eaa_member_proper M classic HM j index table table
    (ecs_address_unique stride code assignment j index Hj Hi) (er_eq_refl M A table)) Hbit).
Qed.

Theorem ecs_value_denote rho tt tD ts tc ta tv table D stride code assignment value :
  er_term_denote M rho tt table -> er_term_denote M rho tD D ->
  er_term_denote M rho ts stride -> er_term_denote M rho tc code ->
  er_term_denote M rho ta assignment -> er_term_denote M rho tv value ->
  (er_formula_denote M rho (ecs_value_formula tt tD ts tc ta tv) <->
   ecs_value M table D stride code assignment value).
Proof.
  intros Ht HD Hs Hc Ha Hv. destruct (ecs_address_total stride code assignment) as [i Hi].
  unfold ecs_value_formula. rewrite (ecs_value_at table D stride code assignment value i Hi).
  apply (ean_field_denote M classic A rho tt tD (ecs_address_term ts tc ta) tv table D i value);
    try assumption. exact (proj2 (ecs_address_denote rho ts tc ta stride code assignment i Hs Hc Ha) Hi).
Qed.

Theorem ecs_truth_denote rho tt ts tc ta table stride code assignment :
  er_term_denote M rho tt table -> er_term_denote M rho ts stride ->
  er_term_denote M rho tc code -> er_term_denote M rho ta assignment ->
  (er_formula_denote M rho (ecs_truth_formula tt ts tc ta) <->
   ecs_truth M table stride code assignment).
Proof.
  intros Ht Hs Hc Ha. destruct (ecs_address_total stride code assignment) as [i Hi].
  unfold ecs_truth_formula. rewrite (ecs_truth_at table stride code assignment i Hi).
  apply (eaa_member_denote M classic HM rho (ecs_address_term ts tc ta) tt i table); [|exact Ht].
  exact (proj2 (ecs_address_denote rho ts tc ta stride code assignment i Hs Hc Ha) Hi).
Qed.

Theorem ecs_value_unique table D stride code assignment a b :
  ecs_value M table D stride code assignment a -> ecs_value M table D stride code assignment b ->
  er_equality M a b.
Proof.
  destruct (ecs_address_total stride code assignment) as [i Hi].
  rewrite !(ecs_value_at table D stride code assignment _ i Hi).
  exact (ean_field_unique M classic HM table D i a b).
Qed.

End Access.

Print Assumptions ecs_sequence_capacity_monotone.
Print Assumptions ecs_push_within.
Print Assumptions ecs_address_denote.
Print Assumptions ecs_address_unique.
Print Assumptions ecs_value_denote.
Print Assumptions ecs_truth_denote.
Print Assumptions ecs_value_unique.
