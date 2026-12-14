(** Carrier-level semantics of the exact reverse-coded tower formulas.
    Initial/final fields, both bounds, and the original exponent edge are
    retained.  These lemmas apply to arbitrary setoid models of EA. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas SuperexponentialCut
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeOrder EANativeCodingSyntax EANativeCodingAlgebra EANativeFieldSemantics.
Import ListNotations.
Unset Implicit Arguments.

Definition ent_tower_edge M c w B i si := exists x y,
  er_order M x B /\ er_order M y B /\
  ean_field M c w si x /\ ean_field M c w i y /\ er_exponent M x y.

Definition ent_tower_edges M c w n B := forall i si,
  er_order M i n -> er_successor M i si -> er_order M si n ->
  ent_tower_edge M c w B i si.

Definition ent_tower_trace M c w n B := exists z sn,
  er_zero M z /\ er_successor M n sn /\ ean_sequence_bound M c w sn /\
  ean_field M c w n z /\
  (exists r, er_order M r B /\ ean_field M c w z r) /\ ent_tower_edges M c w n B.

Definition ent_bounded_tower M n v := exists c,
  ent_tower_trace M c v n v /\ exists z, er_zero M z /\ ean_field M c v z v.

Definition ent_superexp M n := exists v, ent_bounded_tower M n v.

Lemma ent_tower_relation_denote M (A : er_algebra M) rho x y :
  er_formula_denote M (er_extend M y (er_extend M x rho)) tower_relation_formula <->
  er_exponent M x y.
Proof.
  unfold tower_relation_formula.
  rewrite (enc_eq_value M A _ (Var 0) (exp2 (Var 1)) y
    (er_var_eval M A (er_extend M y (er_extend M x rho)) 0)),
    (erv_unary_variable M A _ 1 1 y). reflexivity.
Qed.

Theorem ent_tower_step_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho tc tw tB ti c w B i si :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tB B -> er_term_denote M rho ti i -> er_successor M i si ->
  (er_formula_denote M rho (trace_step_formula tc tw tB ti tower_relation_formula) <->
    ent_tower_edge M c w B i si).
Proof.
  intros Hc Hw HB Hi Hsi. unfold trace_step_formula.
  rewrite (enc_bounded_exists_denote M classic A rho tB _ B HB).
  assert (E : forall x,
    er_formula_denote M (er_extend M x rho)
      (bounded_exists (ren_term S tB)
        (And (field_formula (ren_term S (ren_term S tc))
          (ren_term S (ren_term S tw)) (succ (ren_term S (ren_term S ti))) (Var 1))
          (And (field_formula (ren_term S (ren_term S tc))
            (ren_term S (ren_term S tw)) (ren_term S (ren_term S ti)) (Var 0))
            tower_relation_formula))) <->
    exists y, er_order M y B /\ ean_field M c w si x /\
      ean_field M c w i y /\ er_exponent M x y).
  { intro x. rewrite (enc_bounded_exists_denote M classic A _ _ _ B
      (proj2 (enc_term_lift M rho tB x B) HB)).
    assert (F : forall y,
      er_formula_denote M (er_extend M y (er_extend M x rho))
        (And (field_formula (ren_term S (ren_term S tc))
          (ren_term S (ren_term S tw)) (succ (ren_term S (ren_term S ti))) (Var 1))
          (And (field_formula (ren_term S (ren_term S tc))
            (ren_term S (ren_term S tw)) (ren_term S (ren_term S ti)) (Var 0))
            tower_relation_formula)) <->
      ean_field M c w si x /\ ean_field M c w i y /\ er_exponent M x y).
    { intro y. rewrite !er_and_denote by exact classic.
      assert (Hcc : er_term_denote M (er_extend M y (er_extend M x rho))
        (ren_term S (ren_term S tc)) c).
      { apply (proj2 (enc_term_lift M _ _ y c)), (proj2 (enc_term_lift M _ _ x c)), Hc. }
      assert (Hww : er_term_denote M (er_extend M y (er_extend M x rho))
        (ren_term S (ren_term S tw)) w).
      { apply (proj2 (enc_term_lift M _ _ y w)), (proj2 (enc_term_lift M _ _ x w)), Hw. }
      assert (Hii : er_term_denote M (er_extend M y (er_extend M x rho))
        (ren_term S (ren_term S ti)) i).
      { apply (proj2 (enc_term_lift M _ _ y i)), (proj2 (enc_term_lift M _ _ x i)), Hi. }
      rewrite (ean_field_denote M classic A _ _ _ _ _ c w si x Hcc Hww
        (er_fn1_eval M _ 0 _ i si Hii Hsi) (er_var_eval M A _ 1)),
        (ean_field_denote M classic A _ _ _ _ _ c w i y Hcc Hww Hii (er_var_eval M A _ 0)),
        (ent_tower_relation_denote M A rho x y). reflexivity. }
    setoid_rewrite F. reflexivity. }
  setoid_rewrite E. unfold ent_tower_edge. split.
  - intros [x [Hx H]]. destruct H as [y [Hy [Hf [Hg He]]]].
    exists x,y. exact (conj Hx (conj Hy (conj Hf (conj Hg He)))).
  - intros [x [y [Hx [Hy [Hf [Hg He]]]]]]. exists x. split; [exact Hx|].
    exists y. exact (conj Hy (conj Hf (conj Hg He))).
Qed.

Theorem ent_tower_edges_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho tc tw tn tB c w n B :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tB B ->
  (er_formula_denote M rho (trace_edges_formula tc tw tn tB tower_relation_formula) <->
    ent_tower_edges M c w n B).
Proof.
  intros Hc Hw Hn HB. unfold trace_edges_formula.
  rewrite (enc_bounded_forall_denote M A rho tn _ n Hn).
  assert (R : ren (up_ren (up_ren S)) tower_relation_formula = tower_relation_formula)
    by reflexivity. rewrite R. unfold ent_tower_edges.
  split.
  - intros H i si Hin Hsi Hsin.
    apply (proj1 (ent_tower_step_denote M classic A (er_extend M i rho)
      (ren_term S tc) (ren_term S tw) (ren_term S tB) (Var 0) c w B i si
      (proj2 (enc_term_lift M rho tc i c) Hc)
      (proj2 (enc_term_lift M rho tw i w) Hw)
      (proj2 (enc_term_lift M rho tB i B) HB) (er_var_eval M A _ 0) Hsi)).
    apply (H i Hin). exact (proj2 (er_le_values M A _ (succ (Var 0)) (ren_term S tn) si n
      (er_fn1_eval M _ 0 (Var 0) i si (er_var_eval M A _ 0) Hsi)
      (proj2 (enc_term_lift M rho tn i n) Hn)) Hsin).
  - intros H i Hin Hsin. destruct (er_unary_total M A 0 i) as [si Hsi].
    apply (proj2 (ent_tower_step_denote M classic A (er_extend M i rho)
      (ren_term S tc) (ren_term S tw) (ren_term S tB) (Var 0) c w B i si
      (proj2 (enc_term_lift M rho tc i c) Hc)
      (proj2 (enc_term_lift M rho tw i w) Hw)
      (proj2 (enc_term_lift M rho tB i B) HB) (er_var_eval M A _ 0) Hsi)).
    apply (H i si Hin Hsi).
    exact (proj1 (er_le_values M A _ (succ (Var 0)) (ren_term S tn) si n
      (er_fn1_eval M _ 0 (Var 0) i si (er_var_eval M A _ 0) Hsi)
      (proj2 (enc_term_lift M rho tn i n) Hn)) Hsin).
Qed.

Lemma ent_tower_head_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho tc tw tB c w B z :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tB B -> er_zero M z ->
  (er_formula_denote M rho (trace_head_formula tc tw tB) <->
    exists r, er_order M r B /\ ean_field M c w z r).
Proof.
  intros Hc Hw HB Hz. unfold trace_head_formula.
  rewrite (enc_bounded_exists_denote M classic A rho tB _ B HB).
  assert (E : forall r, er_formula_denote M (er_extend M r rho)
    (field_formula (ren_term S tc) (ren_term S tw) zero (Var 0)) <-> ean_field M c w z r).
  { intro r. apply (ean_field_denote M classic A _ _ _ _ _ c w z r);
      [now apply (proj2 (enc_term_lift M rho tc r c))
      |now apply (proj2 (enc_term_lift M rho tw r w))
      |exact Hz|apply er_var_eval, A]. }
  setoid_rewrite E. reflexivity.
Qed.

Lemma ent_tower_formula_values M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho tc tw tn tB c w n B z sn :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tB B -> er_zero M z -> er_successor M n sn ->
  (er_formula_denote M rho (tower_formula tc tw tn tB) <->
    ean_sequence_bound M c w sn /\ ean_field M c w n z /\
    (exists r, er_order M r B /\ ean_field M c w z r) /\ ent_tower_edges M c w n B).
Proof.
  intros Hc Hw Hn HB Hz Hsn. unfold tower_formula, trace_formula.
  rewrite !er_and_denote by exact classic.
  rewrite (ean_sequence_bound_denote M A rho tc tw (succ tn) c w sn Hc Hw
    (er_fn1_eval M rho 0 tn n sn Hn Hsn)),
    (ean_field_denote M classic A rho tc tw tn zero c w n z Hc Hw Hn Hz),
    (ent_tower_head_denote M classic A rho tc tw tB c w B z Hc Hw HB Hz),
    (ent_tower_edges_denote M classic A rho tc tw tn tB c w n B Hc Hw Hn HB).
  reflexivity.
Qed.

Theorem ent_tower_trace_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho tc tw tn tB c w n B :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tB B ->
  (er_formula_denote M rho (tower_formula tc tw tn tB) <-> ent_tower_trace M c w n B).
Proof.
  intros Hc Hw Hn HB. split.
  - intro H. destruct (er_zero_total M A) as [z Hz], (er_unary_total M A 0 n) as [sn Hsn].
    exists z,sn. split; [exact Hz|]. split; [exact Hsn|].
    exact (proj1 (ent_tower_formula_values M classic A rho tc tw tn tB c w n B z sn
      Hc Hw Hn HB Hz Hsn) H).
  - intros [z [sn [Hz [Hsn H]]]].
    exact (proj2 (ent_tower_formula_values M classic A rho tc tw tn tB c w n B z sn
      Hc Hw Hn HB Hz Hsn) H).
Qed.

Lemma ent_tower_trace_code_bound M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) rho tc tw tn tB c w n B cap :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tB B ->
  er_term_denote M rho (exp2 (mul tw (succ tn))) cap ->
  ent_tower_trace M c w n B -> er_order M c cap.
Proof.
  intros Hc Hw Hn HB Hcap H. pose (A := er_model_algebra M HM).
  apply (proj2 (ent_tower_trace_denote M classic A rho tc tw tn tB c w n B Hc Hw Hn HB)) in H.
  unfold tower_formula, trace_formula in H. apply (er_and_denote M classic) in H as [H _].
  change (~ er_formula_denote M rho (le (exp2 (mul tw (succ tn))) tc)) in H.
  destruct (ean_order_total M classic HM c cap) as [Hle|Hle]; [exact Hle|].
  exfalso. apply H, (proj2 (er_le_values M A rho _ _ cap c Hcap Hc)), Hle.
Qed.

Theorem ent_bounded_tower_denote M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) rho tn tv n v : er_term_denote M rho tn n -> er_term_denote M rho tv v ->
  (er_formula_denote M rho (bounded_tower_formula tn tv) <-> ent_bounded_tower M n v).
Proof.
  intros Hn Hv. pose (A := er_model_algebra M HM).
  destruct (er_term_total M A rho (exp2 (mul tv (succ tn)))) as [cap Hcap].
  unfold bounded_tower_formula.
  rewrite (enc_bounded_exists_denote M classic A rho _ _ cap Hcap).
  assert (D : forall c, er_formula_denote M (er_extend M c rho)
    (And (tower_formula (Var 0) (ren_term S tv) (ren_term S tn) (ren_term S tv))
      (field_formula (Var 0) (ren_term S tv) zero (ren_term S tv))) <->
    ent_tower_trace M c v n v /\ exists z, er_zero M z /\ ean_field M c v z v).
  { intro c. rewrite (er_and_denote M classic),
      (ent_tower_trace_denote M classic A (er_extend M c rho) (Var 0) (ren_term S tv)
        (ren_term S tn) (ren_term S tv) c v n v (er_var_eval M A _ 0)
        (proj2 (enc_term_lift M rho tv c v) Hv)
        (proj2 (enc_term_lift M rho tn c n) Hn)
        (proj2 (enc_term_lift M rho tv c v) Hv)).
    assert (F : er_formula_denote M (er_extend M c rho)
      (field_formula (Var 0) (ren_term S tv) zero (ren_term S tv)) <->
      exists z, er_zero M z /\ ean_field M c v z v).
    { split.
      - intro H. destruct (er_zero_total M A) as [z Hz]. exists z. split; [exact Hz|].
        exact (proj1 (ean_field_denote M classic A (er_extend M c rho)
          (Var 0) (ren_term S tv) zero (ren_term S tv) c v z v
          (er_var_eval M A _ 0) (proj2 (enc_term_lift M rho tv c v) Hv) Hz
          (proj2 (enc_term_lift M rho tv c v) Hv)) H).
      - intros [z [Hz H]]. exact (proj2 (ean_field_denote M classic A (er_extend M c rho)
          (Var 0) (ren_term S tv) zero (ren_term S tv) c v z v
          (er_var_eval M A _ 0) (proj2 (enc_term_lift M rho tv c v) Hv) Hz
          (proj2 (enc_term_lift M rho tv c v) Hv)) H). }
    now rewrite F. }
  setoid_rewrite D. unfold ent_bounded_tower. split.
  - intros [c [_ H]]. now exists c.
  - intros [c [H Hfinal]]. exists c. split; [|now split].
    apply (ent_tower_trace_code_bound M classic HM (er_extend M c rho) (Var 0)
      (ren_term S tv) (ren_term S tn) (ren_term S tv) c v n v cap
      (er_var_eval M A _ 0) (proj2 (enc_term_lift M rho tv c v) Hv)
      (proj2 (enc_term_lift M rho tn c n) Hn) (proj2 (enc_term_lift M rho tv c v) Hv)).
    + change (er_term_denote M (er_extend M c rho)
        (ren_term S (exp2 (mul tv (succ tn)))) cap).
      exact (proj2 (enc_term_lift M rho _ c cap) Hcap).
    + exact H.
Qed.

Theorem ent_superexp_denote M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) rho tn n : er_term_denote M rho tn n ->
  (er_formula_denote M rho (superexp_cut_formula tn) <-> ent_superexp M n).
Proof.
  intro Hn. pose (A := er_model_algebra M HM). unfold superexp_cut_formula, ent_superexp.
  rewrite (er_ex_denote M classic).
  assert (E : forall v, er_formula_denote M (er_extend M v rho)
    (bounded_tower_formula (ren_term S tn) (Var 0)) <-> ent_bounded_tower M n v).
  { intro v. apply (ent_bounded_tower_denote M classic HM _ _ _ n v);
      [exact (proj2 (enc_term_lift M rho tn v n) Hn)|apply er_var_eval, A]. }
  setoid_rewrite E. reflexivity.
Qed.

Print Assumptions ent_tower_step_denote.
Print Assumptions ent_tower_trace_denote.
Print Assumptions ent_bounded_tower_denote.
Print Assumptions ent_superexp_denote.
