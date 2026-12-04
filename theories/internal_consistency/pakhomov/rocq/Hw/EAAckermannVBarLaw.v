(** The actual H hierarchy axiom for the bounded Ackermann construction.
    No chosen representative of the V-bar graph is required. *)
From Hw Require Import EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativePredecessor EANativeCodingAlgebra EANativeFieldSemantics
  EANativeTowerSemantics EAAckermannBits EAAckermannBounds
  EAAckermannHierarchyTrace EAAckermannVBarSemantics EAAckermannVBarExistence.
Unset Implicit Arguments.

Section VBarLaw.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eav_mask_subset q e m a : er_exponent M q e -> er_successor M m e ->
  (eaa_subset M a m <-> er_order M a m).
Proof.
  intros He Hm. split; [apply eaa_subset_order; assumption|]. intros Ham i Hi.
  apply (proj2 (eaa_mask_members M classic HM q e m He Hm i)).
  apply (eaa_member_below_exponent M classic HM i a q e He); [|exact Hi].
  intro Hea. exact (ean_successor_strict M classic HM m e Hm
    (ean_order_transitive M classic HM e a m Hea Ham)).
Qed.

Theorem eav_graph_contains_set c w n B x v : ent_tower_trace M c w n B ->
  eav_graph M c w n B x v -> eaa_subset M x v.
Proof.
  intros Htrace Hgraph. destruct (eav_graph_boundary M classic HM c w n B x v Htrace Hgraph)
    as [t [q [Hv [Hexp [_ [_ [_ Htx]]]]]]].
  apply (proj2 (eav_mask_subset q t v x Hexp Hv)).
  exact (eav_graph_contains_code M classic HM c w n B x v Hgraph).
Qed.

Theorem eav_graph_transitive c w n B x v : ent_tower_trace M c w n B ->
  eav_graph M c w n B x v -> forall i j,
  eaa_member M i v -> eaa_member M j i -> eaa_member M j v.
Proof.
  intros Htrace Hgraph i j Hi Hj.
  destruct (eav_graph_boundary M classic HM c w n B x v Htrace Hgraph)
    as [t [q [Hv [Hexp [_ [_ [_ Htx]]]]]]].
  apply (proj2 (eaa_mask_members M classic HM q t v Hexp Hv j)). intro Hqj.
  apply (proj1 (eaa_mask_members M classic HM q t v Hexp Hv i) Hi).
  exact (ean_order_transitive M classic HM q j i Hqj
    (eaa_member_index_bound M classic HM j i Hj)).
Qed.

Theorem eav_recursive c w n B x v : ent_tower_trace M c w n B ->
  eav_graph M c w n B x v -> forall y,
  (eaa_member M y v <-> exists z u,
    eaa_member M z x /\ eav_graph M c w n B z u /\ eaa_subset M y u).
Proof.
  intros Htrace Hgraph y.
  destruct (eav_graph_boundary M classic HM c w n B x v Htrace Hgraph)
    as [t [q [Hv [Hqt [HqB [Hlevelq [Hqx Htx]]]]]]].
  rewrite (eaa_mask_members M classic HM q t v Hqt Hv y). split.
  - intro Hqy. assert (Hnz : ~er_zero M q).
    { intro Hz. exact (Hqy (ean_zero_le M classic HM q y Hz)). }
    destruct (eah_level_lower M classic HM c w n B q Htrace Hlevelq Hnz)
      as [r [HrB [Hlevelr [Hrq Hgap]]]].
    destruct (ean_predecessor M classic HM q Hnz) as [u Hu].
    destruct (eaa_high_member M classic HM x r q Hrq Hqx) as [z [Hz Hrz]].
    assert (Hqz : ~er_order M q z).
    { exact (eaa_member_below_exponent M classic HM z x q t Hqt Htx Hz). }
    exists z,u. split; [exact Hz|]. split.
    + exact (eav_graph_from_gap M classic HM c w n B z u q r
        HqB Hlevelq Hu Hrz Hqz Hgap).
    + apply (proj2 (eav_mask_subset r q u y Hrq Hu)).
      exact (eav_below_successor M classic HM y u q Hu Hqy).
  - intros [z [u [Hz [Hu Hsub]]]].
    assert (Hqz : ~er_order M q z).
    { exact (eaa_member_below_exponent M classic HM z x q t Hqt Htx Hz). }
    pose proof (eav_graph_below_candidate M classic HM c w n B z u q Hu HqB
      (conj Hlevelq Hqz)) as Hqu.
    intro Hqy. apply Hqu. exact (ean_order_transitive M classic HM q y u Hqy
      (eaa_subset_order M classic HM y u Hsub)).
Qed.

Theorem eav_member_domain D x i : eah_domain M D x -> eaa_member M i x -> eah_domain M D i.
Proof.
  intros Hx Hi HDi. apply Hx. exact (ean_order_transitive M classic HM D i x HDi
    (eaa_member_index_bound M classic HM i x Hi)).
Qed.

Theorem eav_recursive_bounded c w n B z0 D x v : er_zero M z0 -> ean_field M c w z0 D ->
  ent_tower_trace M c w n B -> eah_domain M D x -> eav_graph M c w n B x v -> forall y,
  (eaa_member M y v <-> exists z u, eah_domain M D z /\ eah_domain M D u /\
    eaa_member M z x /\ eav_graph M c w n B z u /\ eaa_subset M y u).
Proof.
  intros Hz0 HD Htrace Hx Hgraph y. rewrite (eav_recursive c w n B x v Htrace Hgraph y).
  split.
  - intros [z [u [Hz [Hu Hsub]]]]. exists z,u.
    pose proof (eav_member_domain D x z Hx Hz) as Hdz. split; [exact Hdz|].
    split; [exact (eav_graph_domain M classic HM c w n B z0 D z u Hz0 HD Htrace Hdz Hu)|].
    auto.
  - intros [z [u [_ [_ [Hz [Hu Hsub]]]]]]. exists z,u. auto.
Qed.

End VBarLaw.

Print Assumptions eav_graph_contains_set.
Print Assumptions eav_graph_transitive.
Print Assumptions eav_recursive.
Print Assumptions eav_recursive_bounded.
