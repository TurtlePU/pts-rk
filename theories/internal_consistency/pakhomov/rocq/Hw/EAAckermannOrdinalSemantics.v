(** Exact relational semantics for the bounded set-successor trace. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax
  EANativeEvalTactics EANativeOrder EANativeFieldSemantics
  EANativeFields EANativeRecodingSemantics EANativeTowerSemantics
  EAAckermannSyntax EAAckermannBits EAAckermannNumerals EAAckermannOrdinalSyntax.
Unset Implicit Arguments.

Definition eao_edge M c w B i si := exists x y,
  er_order M x B /\ er_order M y B /\
  ean_field M c w si x /\ ean_field M c w i y /\ eaa_set_successor M x y.
Definition eao_edges M c w n B := forall i si,
  er_order M i n -> er_successor M i si -> er_order M si n -> eao_edge M c w B i si.
Definition eao_trace M c w n B := exists z sn,
  er_zero M z /\ er_successor M n sn /\ ean_sequence_bound M c w sn /\
  ean_field M c w n z /\
  (exists r, er_order M r B /\ ean_field M c w z r) /\ eao_edges M c w n B.
Definition eao_sum_lt M i k n := exists v, er_addition M i k v /\ ~er_order M n v.
Definition eao_result M d B k t := eao_trace M d B k B /\
  exists z a, er_zero M z /\ er_order M a B /\ ean_field M d B z a /\ ~er_order M t a.
Definition eao_stage M c w n B k := forall i t,
  er_order M i n -> er_order M t B -> eao_sum_lt M i k n -> ean_field M c w i t ->
  exists d, eao_result M d B k t.

Section OrdinalSemantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eao_successor_denote rho ta tb a b :
  er_term_denote M rho ta a -> er_term_denote M rho tb b ->
  (er_formula_denote M rho (eao_successor_formula ta tb) <-> eaa_set_successor M a b).
Proof.
  intros Ha Hb. unfold eao_successor_formula.
  rewrite (er_and_denote M classic), (er_le_values M A rho ta tb a b Ha Hb),
    (enc_bounded_forall_denote M A rho tb _ b Hb).
  assert (E : forall i, er_formula_denote M (er_extend M i rho)
    (Iff (eaa_member_formula (Var 0) (ren_term S tb))
      (Or (Eq (Var 0) (ren_term S ta)) (eaa_member_formula (Var 0) (ren_term S ta)))) <->
    (eaa_member M i b <-> er_equality M i a \/ eaa_member M i a)).
  { intro i. rewrite (er_iff_denote M classic), (er_or_denote M classic),
      (eaa_member_denote M classic HM (er_extend M i rho) (Var 0) (ren_term S tb) i b
        ltac:(enc_eval A) ltac:(enc_eval A)),
      (eaa_member_denote M classic HM (er_extend M i rho) (Var 0) (ren_term S ta) i a
        ltac:(enc_eval A) ltac:(enc_eval A)),
      (er_eq_values M A (er_extend M i rho) (Var 0) (ren_term S ta) i a
        ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. split.
  - intros [Hab H] i. split.
    + intro Hi. exact (proj1 (H i (eaa_member_index_bound M classic HM i b Hi)) Hi).
    + intro Hi. assert (Hib : er_order M i b).
      { apply (ean_order_transitive M classic HM i a b); [|exact Hab].
        destruct Hi as [Ei|Hi]; [|exact (eaa_member_index_bound M classic HM i a Hi)].
        exact (proj2 (er_order_proper M A i a a a Ei (er_eq_refl M A a))
          (ean_order_reflexive M classic HM a)). }
      exact (proj2 (H i Hib) Hi).
  - intro H. split.
    + apply (eaa_member_index_bound M classic HM a b), (eaa_set_successor_member M HM a b), H.
    + intros i _. apply H.
Qed.

Theorem eao_relation_denote rho x y :
  er_formula_denote M (er_extend M y (er_extend M x rho)) eao_relation_formula <->
  eaa_set_successor M x y.
Proof. apply eao_successor_denote; apply er_var_eval, A. Qed.

Theorem eao_step_denote rho tc tw tB ti c w B i si :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tB B -> er_term_denote M rho ti i -> er_successor M i si ->
  (er_formula_denote M rho (trace_step_formula tc tw tB ti eao_relation_formula) <->
    eao_edge M c w B i si).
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
            eao_relation_formula))) <->
    exists y, er_order M y B /\ ean_field M c w si x /\
      ean_field M c w i y /\ eaa_set_successor M x y).
  { intro x. rewrite (enc_bounded_exists_denote M classic A _ _ _ B
      (proj2 (enc_term_lift M rho tB x B) HB)).
    assert (F : forall y,
      er_formula_denote M (er_extend M y (er_extend M x rho))
        (And (field_formula (ren_term S (ren_term S tc))
          (ren_term S (ren_term S tw)) (succ (ren_term S (ren_term S ti))) (Var 1))
          (And (field_formula (ren_term S (ren_term S tc))
            (ren_term S (ren_term S tw)) (ren_term S (ren_term S ti)) (Var 0))
            eao_relation_formula)) <->
      ean_field M c w si x /\ ean_field M c w i y /\ eaa_set_successor M x y).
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
        (eao_relation_denote rho x y). reflexivity. }
    setoid_rewrite F. reflexivity. }
  setoid_rewrite E. unfold eao_edge. split.
  - intros [x [Hx H]]. destruct H as [y [Hy [Hf [Hg He]]]].
    exists x,y. exact (conj Hx (conj Hy (conj Hf (conj Hg He)))).
  - intros [x [y [Hx [Hy [Hf [Hg He]]]]]]. exists x. split; [exact Hx|].
    exists y. exact (conj Hy (conj Hf (conj Hg He))).
Qed.

Theorem eao_edges_denote rho tc tw tn tB c w n B :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tB B ->
  (er_formula_denote M rho (trace_edges_formula tc tw tn tB eao_relation_formula) <->
    eao_edges M c w n B).
Proof.
  intros Hc Hw Hn HB. unfold trace_edges_formula.
  rewrite (enc_bounded_forall_denote M A rho tn _ n Hn).
  assert (R : ren (up_ren (up_ren S)) eao_relation_formula = eao_relation_formula)
    by reflexivity. rewrite R. unfold eao_edges.
  split.
  - intros H i si Hin Hsi Hsin.
    apply (proj1 (eao_step_denote (er_extend M i rho)
      (ren_term S tc) (ren_term S tw) (ren_term S tB) (Var 0) c w B i si
      (proj2 (enc_term_lift M rho tc i c) Hc)
      (proj2 (enc_term_lift M rho tw i w) Hw)
      (proj2 (enc_term_lift M rho tB i B) HB) (er_var_eval M A _ 0) Hsi)).
    apply (H i Hin). exact (proj2 (er_le_values M A _ (succ (Var 0)) (ren_term S tn) si n
      (er_fn1_eval M _ 0 (Var 0) i si (er_var_eval M A _ 0) Hsi)
      (proj2 (enc_term_lift M rho tn i n) Hn)) Hsin).
  - intros H i Hin Hsin. destruct (er_unary_total M A 0 i) as [si Hsi].
    apply (proj2 (eao_step_denote (er_extend M i rho)
      (ren_term S tc) (ren_term S tw) (ren_term S tB) (Var 0) c w B i si
      (proj2 (enc_term_lift M rho tc i c) Hc)
      (proj2 (enc_term_lift M rho tw i w) Hw)
      (proj2 (enc_term_lift M rho tB i B) HB) (er_var_eval M A _ 0) Hsi)).
    apply (H i si Hin Hsi).
    exact (proj1 (er_le_values M A _ (succ (Var 0)) (ren_term S tn) si n
      (er_fn1_eval M _ 0 (Var 0) i si (er_var_eval M A _ 0) Hsi)
      (proj2 (enc_term_lift M rho tn i n) Hn)) Hsin).
Qed.

Lemma eao_trace_values rho tc tw tn tB c w n B z sn :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tB B -> er_zero M z -> er_successor M n sn ->
  (er_formula_denote M rho (eao_trace_formula tc tw tn tB) <->
    ean_sequence_bound M c w sn /\ ean_field M c w n z /\
    (exists r, er_order M r B /\ ean_field M c w z r) /\ eao_edges M c w n B).
Proof.
  intros Hc Hw Hn HB Hz Hsn. unfold eao_trace_formula, trace_formula.
  rewrite !er_and_denote by exact classic.
  rewrite (ean_sequence_bound_denote M A rho tc tw (succ tn) c w sn Hc Hw
    (er_fn1_eval M rho 0 tn n sn Hn Hsn)),
    (ean_field_denote M classic A rho tc tw tn zero c w n z Hc Hw Hn Hz),
    (ent_tower_head_denote M classic A rho tc tw tB c w B z Hc Hw HB Hz),
    (eao_edges_denote rho tc tw tn tB c w n B Hc Hw Hn HB).
  reflexivity.
Qed.

Theorem eao_trace_denote rho tc tw tn tB c w n B :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tB B ->
  (er_formula_denote M rho (eao_trace_formula tc tw tn tB) <-> eao_trace M c w n B).
Proof.
  intros Hc Hw Hn HB. split.
  - intro H. destruct (er_zero_total M A) as [z Hz], (er_unary_total M A 0 n) as [sn Hsn].
    exists z,sn. split; [exact Hz|]. split; [exact Hsn|].
    exact (proj1 (eao_trace_values rho tc tw tn tB c w n B z sn
      Hc Hw Hn HB Hz Hsn) H).
  - intros [z [sn [Hz [Hsn H]]]].
    exact (proj2 (eao_trace_values rho tc tw tn tB c w n B z sn
      Hc Hw Hn HB Hz Hsn) H).
Qed.

End OrdinalSemantics.

Print Assumptions eao_successor_denote.
Print Assumptions eao_trace_denote.
