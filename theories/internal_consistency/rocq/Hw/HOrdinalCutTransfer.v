(** Forward Pi1 comparison between natural ordinals and the actual EA S cut.
    Bounded witnesses are represented below a natural ordinal; no assertion
    that every member of S has an ordinal representative is needed here.
    The only arithmetic interface is the exact three graph correspondences. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation EAInterpretation
  SuperexponentialCut EACodedTraceLaws HInterpretation HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidRankCore HSetoidFiniteRank HSetoidCardinalSets HSetoidCardinalRelations
  HSetoidCardinalOperations HSetoidCardinalBijections HSetoidCardinalOrder
  HOrdinalCardinalComparison HOrdinalSuperexponential HNativeLaws EARelationalSemantics EARelationalModelLaws
  HCardinalTermEvaluation HCardinalRelationalAlgebra HCardinalRelationalBase
  HCardinalEAModel HFiniteMarginSemantics HFiniteMarginConsequence.
Unset Implicit Arguments.

Record hct_graph_agreement (M : h_setoid_structure) tag0 tag1
    (e a m : formula) : Prop := {
  hct_exponent_agreement : forall rho,
    hss_core_nat M (rho 0) -> hss_core_nat M (rho 1) ->
    (hs_formula_denote M rho e <-> hcs_exponent M (rho 0) (rho 1));
  hct_addition_agreement : forall rho,
    hss_core_nat M (rho 0) -> hss_core_nat M (rho 1) -> hss_core_nat M (rho 2) ->
    (hs_formula_denote M rho a <-> hcs_addition M tag0 tag1 (rho 0) (rho 1) (rho 2));
  hct_multiplication_agreement : forall rho,
    hss_core_nat M (rho 0) -> hss_core_nat M (rho 1) -> hss_core_nat M (rho 2) ->
    (hs_formula_denote M rho m <-> hcs_multiplication M (rho 0) (rho 1) (rho 2))
}.

Definition hct_project M tag0 tag1 anchor Hanchor
    (rho : er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor)) : hs_valuation M :=
  fun i => proj1_sig (rho i).

Lemma hct_er_eq_var E (A : er_algebra E) rho t i :
  er_formula_denote E rho (Eq t (Var i)) <-> er_term_denote E rho t (rho i).
Proof.
  split.
  - intro H. apply (proj2 (er_equal_term_evaluations E A rho t (Var i) H (rho i))).
    apply er_eq_refl, A.
  - intro H. exact (er_eq_same_value E A rho t (Var i) (rho i) H (er_eq_refl E A (rho i))).
Qed.

Lemma hct_er_zero E (A : er_algebra E) rho i :
  er_formula_denote E rho (Eq (Var i) zero) <-> er_zero E (rho i).
Proof.
  split.
  - intro H. apply (proj1 (er_equal_term_evaluations E A rho (Var i) zero H (rho i))).
    apply er_eq_refl, A.
  - intro H. exact (er_eq_same_value E A rho (Var i) zero (rho i) (er_eq_refl E A (rho i)) H).
Qed.

Lemma hct_er_unary E (A : er_algebra E) rho f i j :
  er_formula_denote E rho (Eq (Fn1 f (Var i)) (Var j)) <->
  er_unary E f (rho i) (rho j).
Proof.
  rewrite hct_er_eq_var by exact A. cbn [er_term_denote].
  split.
  - intros [x [Ex Hx]].
    exact (proj2 (er_unary_proper E A f (rho i) x (rho j) (rho j)
      Ex (er_eq_refl E A (rho j))) Hx).
  - intro H. exists (rho i). split; [apply er_eq_refl, A|exact H].
Qed.

Lemma hct_er_binary E (A : er_algebra E) rho f i j k :
  er_formula_denote E rho (Eq (Fn2 f (Var i) (Var j)) (Var k)) <->
  er_binary E f (rho i) (rho j) (rho k).
Proof.
  rewrite hct_er_eq_var by exact A. cbn [er_term_denote].
  split.
  - intros [x [y [Ex [Ey Hxy]]]].
    exact (proj2 (er_binary_proper E A f (rho i) x (rho j) y (rho k) (rho k)
      Ex Ey (er_eq_refl E A (rho k))) Hxy).
  - intro H. exists (rho i), (rho j). split; [apply er_eq_refl, A|].
    split; [apply er_eq_refl, A|exact H].
Qed.

Definition hct_is_atom p :=
  match p with Imp _ _ | Not _ | All _ => false | _ => true end.

Theorem hct_atomic_correspondence M (classic : h_classical) (HM : hs_model M)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (Hneq : ~ hs_equality M tag0 tag1) e a m
    (graphs : hct_graph_agreement M tag0 tag1 e a m) p :
  hct_is_atom p = true -> formula_wf TPred p = true ->
  forall rho : er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor),
  (forall i, hss_core_nat M (proj1_sig (rho i))) ->
  (hfm_denote M (h_nat_interpretation 0 e a m) (hss_core_nat M)
     (hct_project M tag0 tag1 anchor Hanchor rho) p <->
   er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) rho
     (ea_superexp_translation p)).
Proof.
  pose (E := hce_cardinal_structure M tag0 tag1 anchor Hanchor).
  pose (A := hce_cardinal_algebra M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq).
  destruct p as [t u|r t|r t u|r t u v|p q|p|p];
    intros Hatom Hw rho Hr; try discriminate.
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Ht Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    change (hs_equality M (proj1_sig (rho i)) (proj1_sig (rho j)) <->
      er_formula_denote E rho (Eq (Var i) (Var j))).
    rewrite (er_eq_values E A rho (Var i) (Var j) (rho i) (rho j)
      (er_eq_refl E A (rho i)) (er_eq_refl E A (rho j))).
    symmetry. exact (hcs_core_nat_equinumerous_iff M classic HM _ _ (Hr i) (Hr j)).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [_ Ht].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    change (hs_formula_denote M (hct_project M tag0 tag1 anchor Hanchor rho) (empty (Var i)) <->
      er_formula_denote E rho (Eq (Var i) zero)).
    rewrite hss_empty_denote, (hct_er_zero E A rho i). reflexivity.
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[_ Ht] Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    destruct r as [|[|r]].
    + change (hs_formula_denote M (hct_project M tag0 tag1 anchor Hanchor rho)
        (Or (mem (Var i) (Var j)) (Eq (Var i) (Var j))) <->
        er_formula_denote E rho (le (Var i) (Var j))).
      rewrite (hss_denote_or M classic),
        (er_le_values E A rho (Var i) (Var j) (rho i) (rho j)
          (er_eq_refl E A (rho i)) (er_eq_refl E A (rho j))).
      symmetry. exact (hcs_core_nat_order_iff M classic HM _ _ (Hr i) (Hr j)).
    + change (hs_formula_denote M (hct_project M tag0 tag1 anchor Hanchor rho)
        (successor (Var i) (Var j)) <->
        er_formula_denote E rho (Eq (Fn1 0 (Var i)) (Var j))).
      rewrite (hss_successor_denote M classic), (hct_er_unary E A rho 0 i j).
      symmetry. exact (hcs_core_nat_successor_iff M classic HM _ _ (Hr i) (Hr j)).
    + change (hs_formula_denote M (hct_project M tag0 tag1 anchor Hanchor rho)
        (instantiate2 e (Var i) (Var j)) <->
        er_formula_denote E rho (Eq (Fn1 1 (Var i)) (Var j))).
      unfold instantiate2. rewrite hs_formula_denote_subst, (hct_er_unary E A rho 1 i j).
      apply (hct_exponent_agreement M tag0 tag1 e a m graphs); apply Hr.
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[[_ Ht] Hu] Hv].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    destruct (predicate_term_is_variable v Hv) as [k ->].
    destruct r.
    + change (hs_formula_denote M (hct_project M tag0 tag1 anchor Hanchor rho)
        (instantiate3 a (Var i) (Var j) (Var k)) <->
        er_formula_denote E rho (Eq (Fn2 0 (Var i) (Var j)) (Var k))).
      unfold instantiate3. rewrite hs_formula_denote_subst, (hct_er_binary E A rho 0 i j k).
      apply (hct_addition_agreement M tag0 tag1 e a m graphs); apply Hr.
    + change (hs_formula_denote M (hct_project M tag0 tag1 anchor Hanchor rho)
        (instantiate3 m (Var i) (Var j) (Var k)) <->
        er_formula_denote E rho (Eq (Fn2 1 (Var i) (Var j)) (Var k))).
      unfold instantiate3. rewrite hs_formula_denote_subst, (hct_er_binary E A rho 1 i j k).
      apply (hct_multiplication_agreement M tag0 tag1 e a m graphs); apply Hr.
Qed.

Theorem hct_project_extended M tag0 tag1 anchor Hanchor I D p x rho :
  hfm_denote M I D
    (hct_project M tag0 tag1 anchor Hanchor
      (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x rho)) p <->
  hfm_denote M I D
    (hs_extend M (proj1_sig x) (hct_project M tag0 tag1 anchor Hanchor rho)) p.
Proof. apply hfm_denote_ext. intros [|i]; reflexivity. Qed.

Theorem hct_bounded_correspondence M (classic : h_classical) (HM : hs_model M)
    (rank_laws : eac_coded_trace_laws)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (Hneq : ~ hs_equality M tag0 tag1) e a m
    (graphs : hct_graph_agreement M tag0 tag1 e a m) p :
  bounded p -> formula_wf TPred p = true ->
  forall rho : er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor),
  (forall i, hss_core_nat M (proj1_sig (rho i))) ->
  (hfm_denote M (h_nat_interpretation 0 e a m) (hss_core_nat M)
     (hct_project M tag0 tag1 anchor Hanchor rho) p <->
   er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) rho
     (ea_superexp_translation p)).
Proof.
  pose (E := hce_cardinal_structure M tag0 tag1 anchor Hanchor).
  pose (A := hce_cardinal_algebra M classic HM tag0 tag1 anchor Hanchor H0 H1 Hneq).
  pose (I := h_nat_interpretation 0 e a m).
  intro Hb. induction Hb; intros Hw rho Hr.
  1-4: apply (hct_atomic_correspondence M classic HM tag0 tag1 anchor Hanchor
    H0 H1 Hneq e a m graphs); [reflexivity|exact Hw|exact Hr].
  - cbn [formula_wf] in Hw.
    change ((~ hfm_denote M I (hss_core_nat M)
      (hct_project M tag0 tag1 anchor Hanchor rho) p) <->
      ~ er_formula_denote E rho (ea_superexp_translation p)).
    unfold I. now rewrite (IHHb Hw rho Hr).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hp Hq].
    change ((hfm_denote M I (hss_core_nat M)
      (hct_project M tag0 tag1 anchor Hanchor rho) p ->
      hfm_denote M I (hss_core_nat M)
      (hct_project M tag0 tag1 anchor Hanchor rho) q) <->
      (er_formula_denote E rho (ea_superexp_translation p) ->
       er_formula_denote E rho (ea_superexp_translation q))).
    unfold I. now rewrite (IHHb1 Hp rho Hr), (IHHb2 Hq rho Hr).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[[_ _] Ht] Hp].
    destruct (predicate_term_is_variable t Ht) as [j ->].
    destruct j as [|j]; [discriminate|].
    change ((forall x, hss_core_nat M x ->
      hfm_denote M I (hss_core_nat M)
        (hs_extend M x (hct_project M tag0 tag1 anchor Hanchor rho))
        (Rel2 0 (Var 0) (Var (S j))) ->
      hfm_denote M I (hss_core_nat M)
        (hs_extend M x (hct_project M tag0 tag1 anchor Hanchor rho)) p) <->
      forall x, er_formula_denote E (er_extend E x rho) superexp_cut_template ->
        er_formula_denote E (er_extend E x rho) (le (Var 0) (Var (S j))) ->
        er_formula_denote E (er_extend E x rho) (ea_superexp_translation p)).
    split.
    + intros Hall x Hsx Hle.
      apply (proj1 (er_le_values E A (er_extend E x rho) (Var 0) (Var (S j)) x (rho j)
        (er_eq_refl E A x) (er_eq_refl E A (rho j)))) in Hle.
      destruct (hcs_core_nat_downward_representative M classic HM
        (proj1_sig x) (proj1_sig (rho j)) (proj2_sig x) (Hr j) Hle)
        as [b [Hbn [Hbelow Hequi]]].
      pose (b' := exist (hss_rank_core M) b
        (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM b Hbn)).
      assert (Hr' : forall i, hss_core_nat M (proj1_sig (er_extend E b' rho i))).
      { intros [|i]; cbn [er_extend]; [exact Hbn|apply Hr]. }
      assert (Heq : forall i, er_equality E
        (er_extend E x rho i) (er_extend E b' rho i)).
      { intros [|i]; cbn [er_extend]; [exact Hequi|apply er_eq_refl, A]. }
      apply (proj2 (er_formula_valuation_proper E A (ea_superexp_translation p)
        (er_extend E x rho) (er_extend E b' rho) Heq)).
      apply (proj1 (IHHb Hp (er_extend E b' rho) Hr')).
      apply (proj2 (hct_project_extended M tag0 tag1 anchor Hanchor I
        (hss_core_nat M) p b' rho)).
      apply (Hall b Hbn).
      apply (proj2 (hfm_order_denote M classic e a m (hss_core_nat M)
        (hs_extend M b (hct_project M tag0 tag1 anchor Hanchor rho))
        (Var 0) (Var (S j)))). exact Hbelow.
    + intros Hall x Hx Hle.
      pose (x' := exist (hss_rank_core M) x
        (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM x Hx)).
      assert (Hr' : forall i, hss_core_nat M (proj1_sig (er_extend E x' rho i))).
      { intros [|i]; cbn [er_extend]; [exact Hx|apply Hr]. }
      apply (proj1 (hct_project_extended M tag0 tag1 anchor Hanchor I
        (hss_core_nat M) p x' rho)).
      apply (proj2 (IHHb Hp (er_extend E x' rho) Hr')).
      apply (Hall x').
      * apply (hse_core_nat_in_superexp_cut M classic HM rank_laws tag0 tag1 anchor
          Hanchor H0 H1 Hneq (er_extend E x' rho)). exact Hx.
      * apply (proj2 (er_le_values E A (er_extend E x' rho)
          (Var 0) (Var (S j)) x' (rho j)
          (er_eq_refl E A x') (er_eq_refl E A (rho j)))).
        apply (proj2 (hcs_core_nat_order_iff M classic HM x (proj1_sig (rho j)) Hx (Hr j))).
        exact (proj1 (hfm_order_denote M classic e a m (hss_core_nat M)
          (hs_extend M x (hct_project M tag0 tag1 anchor Hanchor rho))
          (Var 0) (Var (S j))) Hle).
Qed.

Theorem hct_prefix_forward M (classic : h_classical) (HM : hs_model M)
    (rank_laws : eac_coded_trace_laws)
    tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (Hneq : ~ hs_equality M tag0 tag1) e a m
    (graphs : hct_graph_agreement M tag0 tag1 e a m) k p :
  bounded p -> formula_wf TPred p = true ->
  forall rho : er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor),
  (forall i, hss_core_nat M (proj1_sig (rho i))) ->
  er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) rho
    (ea_superexp_translation (hfm_prefix k p)) ->
  hfm_denote M (h_nat_interpretation 0 e a m) (hss_core_nat M)
    (hct_project M tag0 tag1 anchor Hanchor rho) (hfm_prefix k p).
Proof.
  intros Hb Hp. induction k; intros rho Hr Hsource.
  - exact (proj2 (hct_bounded_correspondence M classic HM rank_laws tag0 tag1 anchor
      Hanchor H0 H1 Hneq e a m graphs p Hb Hp rho Hr) Hsource).
  - pose (E := hce_cardinal_structure M tag0 tag1 anchor Hanchor).
    change (forall x, hss_core_nat M x ->
      hfm_denote M (h_nat_interpretation 0 e a m) (hss_core_nat M)
        (hs_extend M x (hct_project M tag0 tag1 anchor Hanchor rho)) (hfm_prefix k p)).
    intros x Hx.
    pose (x' := exist (hss_rank_core M) x
      (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM x Hx)).
    apply (proj1 (hct_project_extended M tag0 tag1 anchor Hanchor
      (h_nat_interpretation 0 e a m) (hss_core_nat M) (hfm_prefix k p) x' rho)).
    apply (IHk (er_extend E x' rho)).
    + intros [|i]; cbn [er_extend]; [exact Hx|apply Hr].
    + apply (Hsource x').
      apply (hse_core_nat_in_superexp_cut M classic HM rank_laws tag0 tag1 anchor
        Hanchor H0 H1 Hneq (er_extend E x' rho)). exact Hx.
Qed.

Definition hct_uniform_graph_agreement (e a m : formula) : Prop :=
  forall M : h_setoid_structure, hs_model M -> forall tag0 tag1,
    hss_rank_core M tag0 -> hss_rank_core M tag1 -> ~ hs_equality M tag0 tag1 ->
    hct_graph_agreement M tag0 tag1 e a m.

Theorem hct_ea_superexp_cut_sound (classic : h_classical)
    (rank_laws : eac_coded_trace_laws) e a m :
  hct_uniform_graph_agreement e a m -> h_ea_superexp_cut_sound e a m.
Proof.
  intros Hgraphs phi Hpi Hproof M HM anchor Hanchor rho.
  destruct (hfm_accepted_decompose phi Hpi) as [k [q [Hk [-> [Hb [Hq Hscope]]]]]].
  pose (Hacore := hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM anchor Hanchor).
  destruct (hce_cardinal_tags_exist M classic HM anchor Hacore)
    as [tag0 [tag1 [H0 [H1 Hneq]]]].
  pose (E := hce_cardinal_structure M tag0 tag1 anchor Hacore).
  pose (tau := (fun i => exist (hss_rank_core M) (proj1_sig (rho i))
    (hss_core_nat_in_core M classic (hn_rank_core_laws classic) HM _ (proj2_sig (rho i)))) :
    er_valuation E).
  apply (proj2 (hfm_cut_denote_exact M (h_nat_interpretation 0 e a m) (hfm_prefix k q) rho)).
  change (hfm_denote M (h_nat_interpretation 0 e a m) (hss_core_nat M)
    (hct_project M tag0 tag1 anchor Hacore tau) (hfm_prefix k q)).
  apply (hct_prefix_forward M classic HM rank_laws tag0 tag1 anchor Hacore H0 H1 Hneq
    e a m (Hgraphs M HM tag0 tag1 H0 H1 Hneq) k q Hb Hq tau).
  - intro i. exact (proj2_sig (rho i)).
  - exact (hce_cardinal_ea_sound M classic HM tag0 tag1 anchor Hacore H0 H1 Hneq
      (ea_superexp_translation (hfm_prefix k q)) Hproof tau).
Qed.

Theorem hct_ea_to_h_finite_margin (classic : h_classical)
    (rank_laws : eac_coded_trace_laws) e a m phi :
  scoped 2 e = true -> scoped 3 a = true -> scoped 3 m = true ->
  formula_wf TH e = true -> formula_wf TH a = true -> formula_wf TH m = true ->
  hct_uniform_graph_agreement e a m ->
  pi1_pred_sentenceb phi = true -> Provable TEA (ea_superexp_translation phi) ->
  exists n, Provable TH (translate (h_nat_interpretation n e a m) phi).
Proof.
  intros Hse Hsa Hsm Hwe Hwa Hwm Hgraphs Hpi Hproof.
  apply (h_ea_to_h_finite_margin classic e a m phi); try assumption.
  exact (hct_ea_superexp_cut_sound classic rank_laws e a m Hgraphs).
Qed.

Print Assumptions hct_atomic_correspondence.
Print Assumptions hct_bounded_correspondence.
Print Assumptions hct_prefix_forward.
Print Assumptions hct_ea_superexp_cut_sound.
Print Assumptions hct_ea_to_h_finite_margin.
