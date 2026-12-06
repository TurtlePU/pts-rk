(** V-bar existence, uniqueness and closure under an explicit tower trace.
    The least search is bounded by the trace's own field bound. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeModelLaws EANativeOrder EANativePredecessor EANativeCodingAlgebra
  EANativeCodingSyntax EANativeFieldSemantics EANativeFields EANativeEvalTactics
  EANativeTowerSemantics EAAckermannHierarchySyntax EAAckermannHierarchySearch
  EAAckermannHierarchyTrace EAAckermannVBarSemantics.
Import ListNotations.
Unset Implicit Arguments.

Section VBarExistence.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let Base := ean_model_base_laws M classic HM.

Lemma eav_candidate_template_denote c w n x t :
  er_formula_denote M (er_extend M t (enc_values M [c;w;n;x])) eah_candidate_template <->
  eah_candidate M c w n x t.
Proof. apply (eah_candidate_denote M classic HM); enc_eval A. Qed.

Theorem eav_graph_exists_candidate c w n B x a : er_order M a B ->
  eah_candidate M c w n x a -> exists v, eav_graph M c w n B x v.
Proof.
  intros Ha Hcand. destruct (eah_bounded_minimum_witness M classic HM eah_candidate_template
    (enc_values M [c;w;n;x]) B a eah_candidate_template_delta0 Ha
    (proj2 (eav_candidate_template_denote c w n x a) Hcand)) as [t [Ht [HP Hmin]]].
  apply (proj1 (eav_candidate_template_denote c w n x t)) in HP.
  destruct (ean_predecessor M classic HM t) as [v Hv].
  - intro Hz. exact (proj2 HP (ean_zero_le M classic HM t x Hz)).
  - exists v,t. split; [exact Ht|]. split; [exact Hv|]. split; [exact HP|].
    intros s Hs HC. apply Hmin; [exact Hs|].
    exact (proj2 (eav_candidate_template_denote c w n x s) HC).
Qed.

Theorem eav_graph_unique c w n B x v u :
  eav_graph M c w n B x v -> eav_graph M c w n B x u -> er_equality M v u.
Proof.
  intros [t [Ht [Hv [HC Hmin]]]] [s [Hs [Hu [HD Hmin']]]].
  exact (erb_successor_injective M Base v u t s Hv Hu
    (ean_order_antisymmetric M classic HM t s (Hmin s Hs HD) (Hmin' t Ht HC))).
Qed.

Lemma eav_below_successor x v t : er_successor M v t -> ~er_order M t x -> er_order M x v.
Proof.
  intros Hv Htx. destruct (ean_order_total M classic HM x v) as [H|H]; [exact H|].
  destruct (ean_order_discrete M classic HM v x t Hv H) as [E|E]; [|contradiction].
  exact (proj1 (er_order_proper M A v x v v E (er_eq_refl M A v))
    (ean_order_reflexive M classic HM v)).
Qed.

Theorem eav_graph_contains_code c w n B x v :
  eav_graph M c w n B x v -> er_order M x v.
Proof. intros [t [_ [Hv [[_ Htx] _]]]]. exact (eav_below_successor x v t Hv Htx). Qed.

Theorem eav_graph_below_candidate c w n B x v a : eav_graph M c w n B x v ->
  er_order M a B -> eah_candidate M c w n x a -> ~er_order M a v.
Proof.
  intros [t [Ht [Hv [HC Hmin]]]] Ha HD Hav.
  exact (ean_successor_strict M classic HM v t Hv
    (ean_order_transitive M classic HM t a v (Hmin a Ha HD) Hav)).
Qed.

Theorem eav_trace_head_bound c w n B z D : er_zero M z -> ean_field M c w z D ->
  ent_tower_trace M c w n B -> er_order M D B.
Proof.
  intros Hz HD [zz [sn [Hzz [Hsn [Hcap [Hinit [[r [Hr Hrfield]] Hedges]]]]]]].
  pose proof (proj1 (ean_field_proper M classic A c c w w zz z r r
    (er_eq_refl M A c) (er_eq_refl M A w) (er_zero_unique M A zz z Hzz Hz)
    (er_eq_refl M A r)) Hrfield) as Hr'.
  exact (proj2 (er_order_proper M A D r B B
    (ean_field_unique M classic HM c w z D r HD Hr') (er_eq_refl M A B)) Hr).
Qed.

Theorem eav_graph_domain c w n B z D x v : er_zero M z -> ean_field M c w z D ->
  ent_tower_trace M c w n B -> eah_domain M D x -> eav_graph M c w n B x v ->
  eah_domain M D v.
Proof.
  intros Hz HD Htrace Hx Hgraph. apply (eav_graph_below_candidate c w n B x v D Hgraph
    (eav_trace_head_bound c w n B z D Hz HD Htrace)). split; [|exact Hx].
  exists z. split; [exact (ean_zero_le M classic HM z n Hz)|exact HD].
Qed.

Theorem eav_graph_total c w n B z D x : er_zero M z -> ean_field M c w z D ->
  ent_tower_trace M c w n B -> eah_domain M D x ->
  exists v, eah_domain M D v /\ eav_graph M c w n B x v.
Proof.
  intros Hz HD Htrace Hx.
  assert (HC : eah_candidate M c w n x D).
  { split; [exists z; split; [exact (ean_zero_le M classic HM z n Hz)|exact HD]|exact Hx]. }
  destruct (eav_graph_exists_candidate c w n B x D
    (eav_trace_head_bound c w n B z D Hz HD Htrace) HC) as [v Hv].
  exists v. split; [exact (eav_graph_domain c w n B z D x v Hz HD Htrace Hx Hv)|exact Hv].
Qed.

Lemma eav_exponent_strict q t : er_exponent M q t -> ~er_order M t q.
Proof.
  intros He Htq. destruct (er_unary_total M A 0 q) as [sq Hsq].
  exact (ean_successor_strict M classic HM q sq Hsq
    (ean_order_transitive M classic HM sq t q
      (ean_exponent_index_successor M classic HM q sq t Hsq He) Htq)).
Qed.

Theorem eav_graph_boundary c w n B x v : ent_tower_trace M c w n B ->
  eav_graph M c w n B x v -> exists t q,
  er_successor M v t /\ er_exponent M q t /\ er_order M q B /\
  eah_level_value M c w n q /\ er_order M q x /\ ~er_order M t x.
Proof.
  intros Htrace [t [Ht [Hv [[Hlevel Htx] Hmin]]]].
  assert (Hnz : ~er_zero M t) by (intro Hz; exact (Htx (ean_zero_le M classic HM t x Hz))).
  destruct (eah_level_lower M classic HM c w n B t Htrace Hlevel Hnz)
    as [q [Hq [Hlevelq [Hexp Hgap]]]].
  exists t,q. repeat split; try assumption.
  apply classic. intro H. exact (eav_exponent_strict q t Hexp (Hmin q Hq (conj Hlevelq H))).
Qed.

Theorem eav_graph_from_gap c w n B x v t q : er_order M t B ->
  eah_level_value M c w n t -> er_successor M v t -> er_order M q x -> ~er_order M t x ->
  (forall h, eah_level_value M c w n h -> er_order M h q \/ er_order M t h) ->
  eav_graph M c w n B x v.
Proof.
  intros Ht Hlevel Hv Hqx Htx Hgap. exists t. split; [exact Ht|]. split; [exact Hv|].
  split; [now split|]. intros h Hh [Hlevelh Hhx].
  destruct (Hgap h Hlevelh) as [Hhq|Hth]; [|exact Hth].
  exfalso. exact (Hhx (ean_order_transitive M classic HM h q x Hhq Hqx)).
Qed.

End VBarExistence.

Print Assumptions eav_graph_exists_candidate.
Print Assumptions eav_graph_unique.
Print Assumptions eav_graph_total.
Print Assumptions eav_graph_boundary.
