(** Ordering and adjacent gaps in an actual coded tower. All indices and
    values remain in the arbitrary EA carrier, including nonstandard ones. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeModelLaws EANativeOrder
  EANativeInduction EANativeCodingAlgebra EANativeCodingSyntax EANativeFieldSemantics
  EANativeFields EANativeTowerSemantics EANativeTowerBounds EANativeEvalTactics
  EAAckermannHierarchySyntax.
Import ListNotations.
Unset Implicit Arguments.

Definition eah_level_value M c w n t := exists i,
  er_order M i n /\ ean_field M c w i t.
Definition eah_candidate M c w n x t := eah_level_value M c w n t /\ ~ er_order M t x.
Definition eah_domain M D x := ~ er_order M D x.

Definition eah_field_monotone_predicate :=
  Imp (le (Var 0) (Var 4)) (Imp (le (Var 5) (Var 0))
    (ent_field_below_formula (Var 1) (Var 2) (Var 3) (Var 0))).

Section TowerLevels.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let B := ean_model_base_laws M classic HM.

Theorem eah_level_denote rho tc tw tn tt c w n t :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tt t ->
  (er_formula_denote M rho (eah_level_formula tc tw tn tt) <-> eah_level_value M c w n t).
Proof.
  intros Hc Hw Hn Ht. unfold eah_level_formula, eah_level_value.
  rewrite (enc_bounded_exists_denote M classic A rho tn _ n Hn).
  assert (E : forall i, er_formula_denote M (er_extend M i rho)
    (field_formula (ren_term S tc) (ren_term S tw) (Var 0) (ren_term S tt)) <->
    ean_field M c w i t).
  { intro i. apply (ean_field_denote M classic A); enc_eval A. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eah_candidate_denote rho tc tw tn tx tt c w n x t :
  er_term_denote M rho tc c -> er_term_denote M rho tw w -> er_term_denote M rho tn n ->
  er_term_denote M rho tx x -> er_term_denote M rho tt t ->
  (er_formula_denote M rho (eah_candidate_formula tc tw tn tx tt) <->
    eah_candidate M c w n x t).
Proof.
  intros Hc Hw Hn Hx Ht. unfold eah_candidate_formula.
  rewrite (er_and_denote M classic), (eah_level_denote rho tc tw tn tt c w n t Hc Hw Hn Ht).
  change ((eah_level_value M c w n t /\ ~ er_formula_denote M rho (le tt tx)) <->
    eah_candidate M c w n x t).
  rewrite (er_le_values M A rho tt tx t x Ht Hx). reflexivity.
Qed.

Lemma eah_field_monotone_definable c w r n a : ean_bounded_definable M
  (fun i => er_order M i n -> er_order M a i -> ent_field_below M c w r i).
Proof.
  exists eah_field_monotone_predicate, (enc_values M [c;w;r;n;a]). split; [reflexivity|].
  intro i. unfold eah_field_monotone_predicate. cbn [er_formula_denote].
  rewrite !(ean_le_variables M A),
    (ent_field_below_denote M classic HM (er_extend M i (enc_values M [c;w;r;n;a]))
      (Var 1) (Var 2) (Var 3) (Var 0) c w r i
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity.
Qed.

Theorem eah_fields_monotone c w n bound a r : ean_field M c w a r ->
  ent_tower_edges M c w n bound -> forall i x,
  er_order M i n -> er_order M a i -> ean_field M c w i x -> er_order M x r.
Proof.
  intros Hr Hedges.
  assert (H : forall i, er_order M i n -> er_order M a i -> ent_field_below M c w r i).
  { apply (ean_definable_induction M classic HM
      (fun i => er_order M i n -> er_order M a i -> ent_field_below M c w r i)).
    - apply eah_field_monotone_definable.
    - intros z Hz _ Haz x _ Hx.
      pose proof (proj1 (erb_order_zero M B a z Hz) Haz) as Eaz.
      pose proof (proj1 (ean_field_proper M classic A c c w w a z r r
        (er_eq_refl M A c) (er_eq_refl M A w) Eaz (er_eq_refl M A r)) Hr) as Hr'.
      apply (proj2 (er_order_proper M A x r r r
        (ean_field_unique M classic HM c w z x r Hx Hr') (er_eq_refl M A r))),
        (ean_order_reflexive M classic HM r).
    - intros i si Hsi IH Hsin Hasi x _ Hx.
      destruct (proj1 (erb_order_successor M B a i si Hsi) Hasi) as [Hai|Easi].
      + assert (Hin : er_order M i n) by (exact (ean_order_transitive M classic HM i si n
          (ean_successor_le M classic HM i si Hsi) Hsin)).
        destruct (Hedges i si Hin Hsi Hsin) as [u [v [_ [_ [Hu [Hv Hexp]]]]]].
        pose proof (IH Hin Hai v (ean_field_bound M classic HM c w i v Hv) Hv) as Hvr.
        destruct (er_unary_total M A 0 u) as [su Hsu].
        pose proof (ean_order_transitive M classic HM u su v
          (ean_successor_le M classic HM u su Hsu)
          (ean_exponent_index_successor M classic HM u su v Hsu Hexp)) as Huv.
        apply (proj2 (er_order_proper M A x u r r
          (ean_field_unique M classic HM c w si x u Hx Hu) (er_eq_refl M A r))).
        exact (ean_order_transitive M classic HM u v r Huv Hvr).
      + pose proof (proj1 (ean_field_proper M classic A c c w w a si r r
          (er_eq_refl M A c) (er_eq_refl M A w) Easi (er_eq_refl M A r)) Hr) as Hr'.
        apply (proj2 (er_order_proper M A x r r r
          (ean_field_unique M classic HM c w si x r Hx Hr') (er_eq_refl M A r))),
          (ean_order_reflexive M classic HM r). }
  intros i x Hin Hai Hx. exact (H i Hin Hai x (ean_field_bound M classic HM c w i x Hx) Hx).
Qed.

Theorem eah_adjacent_level_gap c w n bound j sj t q :
  ent_tower_edges M c w n bound -> er_order M j n -> er_order M sj n ->
  er_successor M j sj -> ean_field M c w j t -> ean_field M c w sj q ->
  forall h, eah_level_value M c w n h -> er_order M h q \/ er_order M t h.
Proof.
  intros Hedges Hjn Hsjn Hsj Ht Hq h [k [Hkn Hh]].
  destruct (ean_order_total M classic HM k j) as [Hkj|Hjk].
  - right. exact (eah_fields_monotone c w n bound k h Hh Hedges j t Hjn Hkj Ht).
  - destruct (ean_order_discrete M classic HM j k sj Hsj Hjk) as [Ejk|Hsjk].
    + right. apply (eah_fields_monotone c w n bound k h Hh Hedges j t Hjn); [|exact Ht].
      exact (proj1 (er_order_proper M A j k j j Ejk (er_eq_refl M A j))
        (ean_order_reflexive M classic HM j)).
    + left. exact (eah_fields_monotone c w n bound sj q Hq Hedges k h Hkn Hsjk Hh).
Qed.

Theorem eah_level_value_bound c w n bound z D t : er_zero M z ->
  ean_field M c w z D -> ent_tower_edges M c w n bound ->
  eah_level_value M c w n t -> er_order M t D.
Proof. intros Hz HD Hedges [i [Hi Ht]].
  exact (ent_edges_field_bound M classic HM c w n bound z D Hz HD Hedges i t Hi Ht). Qed.

Theorem eah_level_lower c w n bound t : ent_tower_trace M c w n bound ->
  eah_level_value M c w n t -> ~er_zero M t ->
  exists q, er_order M q bound /\ eah_level_value M c w n q /\ er_exponent M q t /\
    forall h, eah_level_value M c w n h -> er_order M h q \/ er_order M t h.
Proof.
  intros [z [sn [Hz [Hsn [Hcap [Hinit [Hhead Hedges]]]]]]] [i [Hin Ht]] Hnz.
  destruct (er_unary_total M A 0 i) as [si Hsi].
  assert (Hsin : er_order M si n).
  { destruct (ean_order_discrete M classic HM i n si Hsi Hin) as [Ein|H]; [|exact H].
    exfalso. apply Hnz.
    pose proof (proj1 (ean_field_proper M classic A c c w w i n t t
      (er_eq_refl M A c) (er_eq_refl M A w) Ein (er_eq_refl M A t)) Ht) as Ht'.
    exact (proj2 (er_zero_proper M A t z
      (ean_field_unique M classic HM c w n t z Ht' Hinit)) Hz). }
  destruct (Hedges i si Hin Hsi Hsin) as [q [v [HqB [_ [Hq [Hv Hexp]]]]]].
  exists q. split; [exact HqB|]. split; [exists si; auto|]. split.
  - exact (proj1 (er_unary_proper M A 1 q q v t (er_eq_refl M A q)
      (ean_field_unique M classic HM c w i v t Hv Ht)) Hexp).
  - exact (eah_adjacent_level_gap c w n bound i si t q Hedges Hin Hsin Hsi Ht Hq).
Qed.

End TowerLevels.

Print Assumptions eah_level_denote.
Print Assumptions eah_fields_monotone.
Print Assumptions eah_level_lower.
