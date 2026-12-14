(** Internal Kuratowski finiteness, with quantification over actual set
    families. This is distinct from external finiteness of the carrier. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HSetoidFiniteRank HSetoidCoreModel HSetoidCoreInduction HSetoidCardinalSets
  HSetoidCardinalRelations.
Import ListNotations.
Unset Implicit Arguments.

Definition hcs_adjoin M a u b := forall z, hs_membership M z b <->
  hs_membership M z a \/ hs_equality M z u.
Definition hcs_union M a b c := forall z, hs_membership M z c <->
  hs_membership M z a \/ hs_membership M z b.
Definition hcs_adjoin_template :=
  All (Iff (mem (Var 0) (Var 3))
    (Or (mem (Var 0) (Var 1)) (Eq (Var 0) (Var 2)))).
Definition hcs_adjoin_formula a u b := h_instance hcs_adjoin_template [a; u; b].
Definition hcs_union_template :=
  All (Iff (mem (Var 0) (Var 3))
    (Or (mem (Var 0) (Var 1)) (mem (Var 0) (Var 2)))).
Definition hcs_union_formula a b c := h_instance hcs_union_template [a; b; c].

Theorem hcs_adjoin_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_adjoin_template <-> hcs_adjoin M (rho 0) (rho 1) (rho 2).
Proof.
  unfold hcs_adjoin_template, hcs_adjoin. rewrite hss_denote_all.
  setoid_rewrite (hss_denote_iff M classic). setoid_rewrite (hss_denote_or M classic).
  setoid_rewrite hss_denote_mem. setoid_rewrite hss_denote_eq.
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.
Theorem hcs_adjoin_formula_denote M (classic : h_classical) rho a u b :
  hs_formula_denote M rho (hcs_adjoin_formula a u b) <->
  hcs_adjoin M (hs_term_denote M rho a) (hs_term_denote M rho u) (hs_term_denote M rho b).
Proof.
  unfold hcs_adjoin_formula. rewrite hss_instance_denote, (hcs_adjoin_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.
Theorem hcs_union_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_union_template <-> hcs_union M (rho 0) (rho 1) (rho 2).
Proof.
  unfold hcs_union_template, hcs_union. rewrite hss_denote_all.
  setoid_rewrite (hss_denote_iff M classic). setoid_rewrite (hss_denote_or M classic).
  setoid_rewrite hss_denote_mem. cbn [hs_term_denote hs_extend]. reflexivity.
Qed.
Theorem hcs_union_formula_denote M (classic : h_classical) rho a b c :
  hs_formula_denote M rho (hcs_union_formula a b c) <->
  hcs_union M (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold hcs_union_formula. rewrite hss_instance_denote, (hcs_union_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hcs_empty_core_exists M (classic : h_classical) : hs_model M -> forall a,
  hss_rank_core M a -> exists e, hss_rank_core M e /\ hss_empty M e.
Proof.
  intros HM a Ha. destruct (hss_rank_core_comprehension M classic HM a (fun _ => a)
    (Not (Eq (Var 0) (Var 0))) Ha eq_refl) as [e [He Hspec]].
  exists e. split; [exact He|]. intros z Hz. apply Hspec in Hz.
  exact (proj2 Hz (hs_model_reflexive M HM z)).
Qed.

Theorem hcs_adjoin_core_exists M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a u,
  hss_rank_core M a -> hss_rank_core M u -> exists b, hss_rank_core M b /\ hcs_adjoin M a u b.
Proof.
  intros HM a u Ha Hu.
  destruct (hss_rank_core_common_ambient M classic rank_laws trichotomy_laws HM a u Ha Hu)
    as [c [Hc [Hac Huc]]].
  pose proof (hss_rank_core_vclosed M rank_laws HM c Hc) as HVc.
  destruct (hss_rank_core_comprehension M classic HM (hs_hierarchy M c)
    (fun n => match n with 0 => a | _ => u end)
    (Or (mem (Var 0) (Var 1)) (Eq (Var 0) (Var 2))) HVc eq_refl) as [b [Hb Hspec]].
  exists b. split; [exact Hb|]. intro z. rewrite Hspec, (hss_denote_or M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend]. split; [tauto|]. intro H. split; [|exact H].
  destruct H as [Hz|Ezu].
  - exact (hss_v_transitive M rank_laws HM c a (hss_member_in_v M rank_laws HM a c Hac) z Hz).
  - apply (proj2 (hs_model_membership_congruent M classic HM z u
      (hs_hierarchy M c) (hs_hierarchy M c) Ezu (hs_model_reflexive M HM _))).
    exact (hss_member_in_v M rank_laws HM u c Huc).
Qed.

Theorem hcs_union_core_exists M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b,
  hss_rank_core M a -> hss_rank_core M b -> exists c, hss_rank_core M c /\ hcs_union M a b c.
Proof.
  intros HM a b Ha Hb.
  destruct (hss_rank_core_common_ambient M classic rank_laws trichotomy_laws HM a b Ha Hb)
    as [d [Hd [Had Hbd]]].
  pose proof (hss_rank_core_vclosed M rank_laws HM d Hd) as HVd.
  destruct (hss_rank_core_comprehension M classic HM (hs_hierarchy M d)
    (fun n => match n with 0 => a | _ => b end)
    (Or (mem (Var 0) (Var 1)) (mem (Var 0) (Var 2))) HVd eq_refl) as [c [Hc Hspec]].
  exists c. split; [exact Hc|]. intro z. rewrite Hspec, (hss_denote_or M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend]. split; [tauto|]. intro H. split; [|exact H].
  destruct H as [Hz|Hz].
  - exact (hss_v_transitive M rank_laws HM d a (hss_member_in_v M rank_laws HM a d Had) z Hz).
  - exact (hss_v_transitive M rank_laws HM d b (hss_member_in_v M rank_laws HM b d Hbd) z Hz).
Qed.

Theorem hcs_adjoin_subset M (classic : h_classical) : hs_model M -> forall a u b c,
  hcs_adjoin M a u b -> hss_subset M a c -> hs_membership M u c -> hss_subset M b c.
Proof.
  intros HM a u b c Hjoin Hac Huc z Hz. apply Hjoin in Hz as [Hz|Ezu].
  - exact (Hac z Hz).
  - apply (proj2 (hs_model_membership_congruent M classic HM z u c c Ezu
      (hs_model_reflexive M HM c))). exact Huc.
Qed.

Theorem hcs_union_unique M (classic : h_classical) : hs_model M -> forall a b c d,
  hcs_union M a b c -> hcs_union M a b d -> hs_equality M c d.
Proof.
  intros HM a b c d Hc Hd. apply (proj2 (hs_model_extensionality M classic HM c d)).
  intro z. specialize (Hc z). specialize (Hd z). tauto.
Qed.

Theorem hcs_union_core M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b c,
  hss_rank_core M a -> hss_rank_core M b -> hcs_union M a b c -> hss_rank_core M c.
Proof.
  intros HM a b c Ha Hb Hc.
  destruct (hcs_union_core_exists M classic rank_laws trichotomy_laws HM a b Ha Hb)
    as [d [Hd Hspec]].
  apply (hss_rank_core_subset_closed M classic HM c d Hd). intros z Hz.
  apply (proj2 (Hspec z)), (proj1 (Hc z)), Hz.
Qed.

Theorem hcs_union_adjoin M a b c u b' c' :
  hcs_union M a b c -> hcs_adjoin M b u b' -> hcs_adjoin M c u c' -> hcs_union M a b' c'.
Proof. intros Hunion Hb Hc z. specialize (Hunion z). specialize (Hb z). specialize (Hc z). tauto. Qed.

Definition hcs_finite M a := forall c,
  (forall e, hss_empty M e -> hs_membership M e c) ->
  (forall x u y, hs_membership M x c -> hs_membership M u a ->
    hcs_adjoin M x u y -> hs_membership M y c) -> hs_membership M a c.

Definition hcs_finite_template :=
  All (Imp (All (Imp (empty (Var 0)) (mem (Var 0) (Var 1))))
    (Imp (All (All (All (Imp (mem (Var 2) (Var 3))
      (Imp (mem (Var 1) (Var 4))
        (Imp (hcs_adjoin_formula (Var 2) (Var 1) (Var 0)) (mem (Var 0) (Var 3))))))))
      (mem (Var 1) (Var 0)))).
Definition hcs_finite_formula a := h_instance hcs_finite_template [a].

Theorem hcs_finite_template_scoped : scoped 1 hcs_finite_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_finite_template_language : formula_wf TH hcs_finite_template = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hcs_finite_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_finite_template <-> hcs_finite M (rho 0).
Proof.
  unfold hcs_finite_template, hcs_finite.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  repeat first [progress setoid_rewrite (hcs_adjoin_formula_denote M classic)
    |progress setoid_rewrite hss_empty_denote
    |progress setoid_rewrite all_law
    |progress setoid_rewrite imp_law].
  setoid_rewrite hss_denote_mem. cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_finite_formula_denote M (classic : h_classical) rho a :
  hs_formula_denote M rho (hcs_finite_formula a) <-> hcs_finite M (hs_term_denote M rho a).
Proof.
  unfold hcs_finite_formula. rewrite hss_instance_denote, (hcs_finite_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hcs_finite_empty M a : hss_empty M a -> hcs_finite M a.
Proof. intros Ha c Hbase Hstep. apply Hbase,Ha. Qed.

Theorem hcs_finite_adjoin M : hs_model M -> forall a u b,
  hcs_finite M a -> hcs_adjoin M a u b -> hcs_finite M b.
Proof.
  intros HM a u b Ha Hjoin c Hbase Hstep.
  apply (Hstep a u b); [|apply (proj2 (Hjoin u)); right; now apply hs_model_reflexive|exact Hjoin].
  apply (Ha c Hbase). intros x v y Hx Hv Hxy. apply (Hstep x v y Hx); [|exact Hxy].
  apply (proj2 (Hjoin v)). now left.
Qed.

Theorem hcs_finite_proper M (classic : h_classical) : hs_model M -> forall a b,
  hs_equality M a b -> hcs_finite M a -> hcs_finite M b.
Proof.
  intros HM a b Eab Ha c Hbase Hstep.
  apply (proj1 (hs_model_membership_congruent M classic HM a b c c Eab (hs_model_reflexive M HM c))).
  apply (Ha c Hbase). intros x u y Hx Hu Hxy. apply (Hstep x u y Hx); [|exact Hxy].
  apply (proj1 (hs_model_membership_congruent M classic HM u u a b (hs_model_reflexive M HM u) Eab)). exact Hu.
Qed.

Theorem hcs_finite_formula_induction M (classic : h_classical)
    (rank_laws : h_rank_core_laws) : hs_model M -> forall a p rho,
  hss_rank_core M a -> hcs_finite M a -> formula_wf TH p = true ->
  (forall e, hss_empty M e -> hs_formula_denote M (hs_extend M e rho) p) ->
  (forall x u y, hss_subset M x a -> hs_membership M u a -> hcs_adjoin M x u y ->
    hs_formula_denote M (hs_extend M x rho) p -> hs_formula_denote M (hs_extend M y rho) p) ->
  hs_formula_denote M (hs_extend M a rho) p.
Proof.
  intros HM a p rho Ha Hfinite Hp Hbase Hstep.
  destruct (hss_rank_core_pow_total M classic rank_laws HM a Ha) as [b [Hpow Hb]].
  destruct (hs_model_separation M classic HM b rho p Hp) as [c Hspec].
  assert (Hac : hs_membership M a c).
  { apply Hfinite.
    - intros e He. apply (proj2 (Hspec e)). split; [|exact (Hbase e He)].
      apply (proj2 (Hpow e)). intros z Hz. exfalso. exact (He z Hz).
    - intros x u y Hx Hu Hxy. destruct (proj1 (Hspec x) Hx) as [Hxb Hpx].
      pose proof (proj1 (Hpow x) Hxb) as Hxa. apply (proj2 (Hspec y)). split.
      + apply (proj2 (Hpow y)). exact (hcs_adjoin_subset M classic HM x u y a Hxy Hxa Hu).
      + exact (Hstep x u y Hxa Hu Hxy Hpx). }
  exact (proj2 (proj1 (Hspec a) Hac)).
Qed.

Definition hcs_finite_union_property :=
  Ex (And (hcs_union_formula (Var 2) (Var 1) (Var 0)) (hcs_finite_formula (Var 0))).

Theorem hcs_finite_union_property_language : formula_wf TH hcs_finite_union_property = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_finite_union_property_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_finite_union_property <->
  exists c, hcs_union M (rho 1) (rho 0) c /\ hcs_finite M c.
Proof.
  unfold hcs_finite_union_property. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hcs_union_formula_denote M classic).
  setoid_rewrite (hcs_finite_formula_denote M classic).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_finite_union M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b c,
  hss_rank_core M a -> hss_rank_core M b -> hcs_finite M a -> hcs_finite M b ->
  hcs_union M a b c -> hcs_finite M c.
Proof.
  intros HM a b c Ha Hb Hfa Hfb Hunion.
  assert (Hproperty : hs_formula_denote M (hs_extend M b (fun _ => a)) hcs_finite_union_property).
  { apply (hcs_finite_formula_induction M classic rank_laws HM b hcs_finite_union_property
      (fun _ => a) Hb Hfb hcs_finite_union_property_language).
    - intros e He. apply (proj2 (hcs_finite_union_property_denote M classic _)). cbn [hs_extend].
      exists a. split; [|exact Hfa]. intro z. split; [now left|]. intros [Hz|Hz]; [exact Hz|].
      exfalso. exact (He z Hz).
    - intros x u y Hxb Hub Hxy Hpx.
      apply (hcs_finite_union_property_denote M classic _) in Hpx as [d [Hd Hfd]].
      cbn [hs_extend] in Hd.
      pose proof (hss_rank_core_subset_closed M classic HM x b Hb Hxb) as Hx.
      pose proof (hss_rank_core_transitive M rank_laws HM u b Hb Hub) as Hu.
      pose proof (hcs_union_core M classic rank_laws trichotomy_laws HM a x d Ha Hx Hd) as Hdcore.
      destruct (hcs_adjoin_core_exists M classic rank_laws trichotomy_laws HM d u Hdcore Hu)
        as [d' [Hd' Hdd']].
      apply (proj2 (hcs_finite_union_property_denote M classic _)). cbn [hs_extend].
      exists d'. split.
      + exact (hcs_union_adjoin M a x d u y d' Hd Hxy Hdd').
      + exact (hcs_finite_adjoin M HM d u d' Hfd Hdd'). }
  apply (hcs_finite_union_property_denote M classic _) in Hproperty as [d [Hd Hfd]].
  cbn [hs_extend] in Hd. apply (hcs_finite_proper M classic HM d c); [|exact Hfd].
  exact (hcs_union_unique M classic HM a b d c Hd Hunion).
Qed.

Print Assumptions hcs_finite_template_denote.
Print Assumptions hcs_adjoin_core_exists.
Print Assumptions hcs_union_core_exists.
Print Assumptions hcs_finite_formula_induction.
Print Assumptions hcs_finite_union.
