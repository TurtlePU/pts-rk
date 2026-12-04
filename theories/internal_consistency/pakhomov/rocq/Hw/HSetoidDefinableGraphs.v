(** A reusable graph constructor indexed by actual H syntax. Semantic
    functionality hypotheses do not add Separation for arbitrary predicates:
    the graph is always separated using [hcs_definable_graph_template p]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HSetoidFiniteRank HSetoidCardinalSets HSetoidCardinalRelations.
Import ListNotations.
Unset Implicit Arguments.

Definition hcs_relation_denote M rho p x y :=
  hs_formula_denote M (hs_extend M x (hs_extend M y rho)) p.
Definition hcs_graph_ren n := match n with 0 => 1 | 1 => 0 | S (S k) => 5 + k end.
Definition hcs_definable_graph_template p :=
  Ex (And (mem (Var 0) (Var 2))
    (Ex (And (mem (Var 0) (Var 4))
      (And (ren hcs_graph_ren p) (h_opair_formula (Var 1) (Var 0) (Var 2)))))).
Definition hcs_definable_graph M rho p a b f := forall t, hs_membership M t f <->
  exists x, hs_membership M x a /\ exists y, hs_membership M y b /\
    hcs_relation_denote M rho p x y /\ hcs_opair M x y t.

Theorem hcs_relation_proper M (classic : h_classical) : hs_model M -> forall rho p x x' y y',
  hs_equality M x x' -> hs_equality M y y' ->
  (hcs_relation_denote M rho p x y <-> hcs_relation_denote M rho p x' y').
Proof.
  intros HM rho p x x' y y' Ex Ey. apply (hs_formula_denote_proper M classic HM).
  intros [|[|n]]; cbn [hs_extend]; [exact Ex|exact Ey|now apply hs_model_reflexive].
Qed.

Theorem hcs_graph_ren_denote M rho p t a b x y :
  hs_formula_denote M (hs_extend M y (hs_extend M x
    (hs_extend M t (hs_extend M a (hs_extend M b rho))))) (ren hcs_graph_ren p) <->
  hcs_relation_denote M rho p x y.
Proof.
  rewrite hs_formula_denote_ren. unfold hcs_relation_denote.
  apply hs_formula_denote_ext. intros [|[|n]]; reflexivity.
Qed.

Theorem hcs_definable_graph_language p : formula_wf TH p = true ->
  formula_wf TH (hcs_definable_graph_template p) = true.
Proof.
  intro Hp. cbn [hcs_definable_graph_template formula_wf And Ex mem].
  rewrite formula_wf_ren, Hp. reflexivity.
Qed.

Theorem hcs_definable_graph_denote M (classic : h_classical) rho p t a b :
  hs_formula_denote M (hs_extend M t (hs_extend M a (hs_extend M b rho)))
    (hcs_definable_graph_template p) <->
  exists x, hs_membership M x a /\ exists y, hs_membership M y b /\
    hcs_relation_denote M rho p x y /\ hcs_opair M x y t.
Proof.
  unfold hcs_definable_graph_template.
  repeat first [progress setoid_rewrite (hcs_opair_formula_denote M classic)
    |progress setoid_rewrite (hss_denote_ex M classic)
    |progress setoid_rewrite (hss_denote_and M classic)].
  setoid_rewrite hcs_graph_ren_denote. setoid_rewrite hss_denote_mem.
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_definable_graph_core M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall rho p a b,
  formula_wf TH p = true -> hss_rank_core M a -> hss_rank_core M b ->
  exists f, hss_rank_core M f /\ hcs_definable_graph M rho p a b f.
Proof.
  intros HM rho p a b Hp Ha Hb.
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM a b Ha Hb)
    as [c [Hc Hproduct]].
  destruct (hss_rank_core_comprehension M classic HM c (hs_extend M a (hs_extend M b rho))
    (hcs_definable_graph_template p) Hc (hcs_definable_graph_language p Hp)) as [f [Hf Hspec]].
  exists f. split; [exact Hf|]. intro t.
  rewrite Hspec, (hcs_definable_graph_denote M classic). split; [tauto|]. intro H. split; [|exact H].
  destruct H as [x [Hx [y [Hy [Hrel Hop]]]]]. apply (proj2 (Hproduct t)).
  exists x. split; [exact Hx|]. exists y. auto.
Qed.

Theorem hcs_definable_graph_edges M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall rho p a b f,
  hss_rank_core M a -> hss_rank_core M b -> hcs_definable_graph M rho p a b f -> forall x y,
  hcs_edge M f x y <-> hs_membership M x a /\ hs_membership M y b /\ hcs_relation_denote M rho p x y.
Proof.
  intros HM rho p a b f Ha Hb Hgraph x y. split.
  - intros [t [Ht Hop]]. apply Hgraph in Ht as [v [Hv [w [Hw [Hrel Hvw]]]]].
    destruct (hcs_opair_injective M classic HM v w x y t Hvw Hop) as [Ex Ey].
    split; [|split].
    + apply (proj1 (hs_model_membership_congruent M classic HM v x a a Ex (hs_model_reflexive M HM a))). exact Hv.
    + apply (proj1 (hs_model_membership_congruent M classic HM w y b b Ey (hs_model_reflexive M HM b))). exact Hw.
    + exact (proj1 (hcs_relation_proper M classic HM rho p v x w y Ex Ey) Hrel).
  - intros [Hx [Hy Hrel]].
    pose proof (hss_rank_core_transitive M rank_laws HM x a Ha Hx) as Hxcore.
    pose proof (hss_rank_core_transitive M rank_laws HM y b Hb Hy) as Hycore.
    destruct (hcs_opair_core_exists M classic rank_laws trichotomy_laws HM x y Hxcore Hycore)
      as [t [Ht Hop]]. exists t. split; [|exact Hop].
    apply (proj2 (Hgraph t)). exists x. split; [exact Hx|]. exists y. auto.
Qed.

Theorem hcs_definable_function M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall rho p a b,
  formula_wf TH p = true -> hss_rank_core M a -> hss_rank_core M b ->
  (forall x, hs_membership M x a -> exists y, hs_membership M y b /\ hcs_relation_denote M rho p x y) ->
  (forall x y z, hs_membership M x a -> hs_membership M y b -> hs_membership M z b ->
    hcs_relation_denote M rho p x y -> hcs_relation_denote M rho p x z -> hs_equality M y z) ->
  exists f, hss_rank_core M f /\ hcs_function M f a b /\ forall x y,
    hcs_edge M f x y <-> hs_membership M x a /\ hs_membership M y b /\ hcs_relation_denote M rho p x y.
Proof.
  intros HM rho p a b Hp Ha Hb Htotal Hunique.
  destruct (hcs_definable_graph_core M classic rank_laws trichotomy_laws HM rho p a b Hp Ha Hb)
    as [f [Hf Hgraph]].
  pose proof (hcs_definable_graph_edges M classic rank_laws trichotomy_laws HM rho p a b f Ha Hb Hgraph) as E.
  exists f. split; [exact Hf|]. split; [|exact E]. constructor.
  - intros t Ht. apply Hgraph in Ht as [x [Hx [y [Hy [Hrel Hop]]]]]. exists x,y. auto.
  - intros x Hx. destruct (Htotal x Hx) as [y [Hy Hrel]]. exists y. split; [exact Hy|].
    apply (proj2 (E x y)). auto.
  - intros x y z Hxy Hxz. apply E in Hxy as [Hx [Hy Rxy]]. apply E in Hxz as [_ [Hz Rxz]].
    exact (Hunique x y z Hx Hy Hz Rxy Rxz).
Qed.

Theorem hcs_definable_bijection M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall rho p a b,
  formula_wf TH p = true -> hss_rank_core M a -> hss_rank_core M b ->
  (forall x, hs_membership M x a -> exists y, hs_membership M y b /\ hcs_relation_denote M rho p x y) ->
  (forall x y z, hs_membership M x a -> hs_membership M y b -> hs_membership M z b ->
    hcs_relation_denote M rho p x y -> hcs_relation_denote M rho p x z -> hs_equality M y z) ->
  (forall x y z, hs_membership M x a -> hs_membership M y a -> hs_membership M z b ->
    hcs_relation_denote M rho p x z -> hcs_relation_denote M rho p y z -> hs_equality M x y) ->
  (forall y, hs_membership M y b -> exists x, hs_membership M x a /\ hcs_relation_denote M rho p x y) ->
  hcs_equinumerous M a b.
Proof.
  intros HM rho p a b Hp Ha Hb Htotal Hunique Hinj Hsurj.
  destruct (hcs_definable_function M classic rank_laws trichotomy_laws HM rho p a b Hp Ha Hb Htotal Hunique)
    as [f [Hf [Hfunc E]]]. exists f. constructor; [exact Hfunc| |].
  - intros x y z Hxz Hyz. apply E in Hxz as [Hx [Hz Rxz]]. apply E in Hyz as [Hy [_ Ryz]].
    exact (Hinj x y z Hx Hy Hz Rxz Ryz).
  - intros y Hy. destruct (Hsurj y Hy) as [x [Hx Rxy]]. exists x. split; [exact Hx|].
    apply (proj2 (E x y)). auto.
Qed.

Print Assumptions hcs_definable_graph_denote.
Print Assumptions hcs_definable_graph_core.
Print Assumptions hcs_definable_function.
Print Assumptions hcs_definable_bijection.
