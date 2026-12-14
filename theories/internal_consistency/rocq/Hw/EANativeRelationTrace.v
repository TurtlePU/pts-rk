(** Exact arbitrary-model semantics of the existing packed relation trace.
    The state relation keeps its original parameter valuation under every
    auxiliary binder.  No standard decoding or recursion is involved. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax
  EANativeFieldSemantics EANativeFields EANativeEvalTactics EANativeTowerSemantics.
Unset Implicit Arguments.

Definition enrt_relation M rho R x y :=
  er_formula_denote M (er_extend M y (er_extend M x rho)) R.
Definition enrt_edge M rho R c w B i si := exists x y,
  er_order M x B /\ er_order M y B /\ ean_field M c w si x /\ ean_field M c w i y /\
  enrt_relation M rho R x y.
Definition enrt_edges M rho R c w n B := forall i si,
  er_order M i n -> er_successor M i si -> er_order M si n -> enrt_edge M rho R c w B i si.
Definition enrt_trace M rho R c w n a B := exists z sn,
  er_zero M z /\ er_successor M n sn /\ ean_sequence_bound M c w sn /\
  ean_field M c w n a /\ (exists r, er_order M r B /\ ean_field M c w z r) /\
  enrt_edges M rho R c w n B.

Section RelationTrace.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma enrt_relation_proper rho R x x' y y' : er_equality M x x' -> er_equality M y y' ->
  (enrt_relation M rho R x y <-> enrt_relation M rho R x' y').
Proof.
  intros Ex Ey. apply er_formula_valuation_proper; [exact A|].
  intros [|[|i]]; [exact Ey|exact Ex|apply er_eq_refl, A].
Qed.

Lemma enrt_relation_lift rho R i x y :
  enrt_relation M (er_extend M i rho) (ren (up_ren (up_ren S)) R) x y <->
  enrt_relation M rho R x y.
Proof.
  unfold enrt_relation. rewrite (er_formula_denote_ren M A).
  apply er_formula_valuation_proper; [exact A|]. intros [|[|j]]; apply er_eq_refl, A.
Qed.

Lemma enrt_step_denote rho R tc tw tB ti c w B i si :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tB B -> er_term_denote M rho ti i -> er_successor M i si ->
  (er_formula_denote M rho (trace_step_formula tc tw tB ti R) <-> enrt_edge M rho R c w B i si).
Proof.
  intros Hc Hw HB Hi Hsi. unfold trace_step_formula.
  rewrite (enc_bounded_exists_denote M classic A rho tB _ B HB).
  assert (E : forall x, er_formula_denote M (er_extend M x rho)
    (bounded_exists (ren_term S tB)
      (And (field_formula (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
          (succ (ren_term S (ren_term S ti))) (Var 1))
        (And (field_formula (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
          (ren_term S (ren_term S ti)) (Var 0)) R))) <->
    exists y, er_order M y B /\ ean_field M c w si x /\ ean_field M c w i y /\
      enrt_relation M rho R x y).
  { intro x. rewrite (enc_bounded_exists_denote M classic A (er_extend M x rho)
      (ren_term S tB) _ B ltac:(enc_eval A)).
    assert (F : forall y, er_formula_denote M (er_extend M y (er_extend M x rho))
      (And (field_formula (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
          (succ (ren_term S (ren_term S ti))) (Var 1))
        (And (field_formula (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
          (ren_term S (ren_term S ti)) (Var 0)) R)) <->
      ean_field M c w si x /\ ean_field M c w i y /\ enrt_relation M rho R x y).
    { intro y. rewrite !(er_and_denote M classic).
      rewrite (ean_field_denote M classic A (er_extend M y (er_extend M x rho))
        (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
        (succ (ren_term S (ren_term S ti))) (Var 1) c w si x
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
        (ean_field_denote M classic A (er_extend M y (er_extend M x rho))
        (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
        (ren_term S (ren_term S ti)) (Var 0) c w i y
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
    setoid_rewrite F. reflexivity. }
  setoid_rewrite E. unfold enrt_edge. split.
  - intros (x & Hx & y & Hy & Hfx & Hfy & HR). exists x,y. auto 7.
  - intros (x & y & Hx & Hy & Hfx & Hfy & HR). exists x. split; [exact Hx|]. exists y. auto.
Qed.

Lemma enrt_edges_denote rho R tc tw tn tB c w n B :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tB B ->
  (er_formula_denote M rho (trace_edges_formula tc tw tn tB R) <-> enrt_edges M rho R c w n B).
Proof.
  intros Hc Hw Hn HB. unfold trace_edges_formula.
  rewrite (enc_bounded_forall_denote M A rho tn _ n Hn). split.
  - intros H i si Hi Hsi Hsin.
    pose proof (H i Hi (proj2 (er_le_values M A (er_extend M i rho)
      (succ (Var 0)) (ren_term S tn) si n ltac:(enc_eval A) ltac:(enc_eval A)) Hsin)) as Hstep.
    apply (proj1 (enrt_step_denote (er_extend M i rho) (ren (up_ren (up_ren S)) R)
      (ren_term S tc) (ren_term S tw) (ren_term S tB) (Var 0) c w B i si
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) Hsi)) in Hstep.
    destruct Hstep as (x & y & Hx & Hy & Hfx & Hfy & HR). exists x,y.
    repeat split; try assumption. now apply enrt_relation_lift in HR.
  - intros H i Hi Hsin. destruct (er_unary_total M A 0 i) as [si Hsi].
    apply (proj2 (enrt_step_denote (er_extend M i rho) (ren (up_ren (up_ren S)) R)
      (ren_term S tc) (ren_term S tw) (ren_term S tB) (Var 0) c w B i si
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) Hsi)).
    destruct (H i si Hi Hsi (proj1 (er_le_values M A (er_extend M i rho)
      (succ (Var 0)) (ren_term S tn) si n ltac:(enc_eval A) ltac:(enc_eval A)) Hsin))
      as (x & y & Hx & Hy & Hfx & Hfy & HR). exists x,y.
    repeat split; try assumption. now apply enrt_relation_lift.
Qed.

Theorem enrt_trace_denote rho R tc tw tn ta tB c w n a B :
  er_term_denote M rho tc c -> er_term_denote M rho tw w -> er_term_denote M rho tn n ->
  er_term_denote M rho ta a -> er_term_denote M rho tB B ->
  (er_formula_denote M rho (trace_formula tc tw tn ta tB R) <-> enrt_trace M rho R c w n a B).
Proof.
  intros Hc Hw Hn Ha HB. destruct (er_zero_total M A) as [z Hz],
    (er_unary_total M A 0 n) as [sn Hsn].
  unfold trace_formula. rewrite !(er_and_denote M classic).
  rewrite (ean_sequence_bound_denote M A rho tc tw (succ tn) c w sn Hc Hw ltac:(enc_eval A)),
    (ean_field_denote M classic A rho tc tw tn ta c w n a Hc Hw Hn Ha),
    (ent_tower_head_denote M classic A rho tc tw tB c w B z Hc Hw HB Hz),
    (enrt_edges_denote rho R tc tw tn tB c w n B Hc Hw Hn HB).
  split.
  - intros (Hcap & Hinit & Hhead & Hedges). exists z,sn. auto 7.
  - intros (zz & ssn & Hzz & Hssn & Hcap & Hinit & [r [Hr Hhead]] & Hedges).
    split.
    + apply (proj1 (ean_sequence_bound_proper M A c c w w ssn sn
        (er_eq_refl M A c) (er_eq_refl M A w) (er_unary_unique M A 0 n ssn sn Hssn Hsn))), Hcap.
    + split; [exact Hinit|]. split; [|exact Hedges]. exists r. split; [exact Hr|].
      apply (proj1 (ean_field_proper M classic A c c w w zz z r r
        (er_eq_refl M A c) (er_eq_refl M A w) (er_zero_unique M A zz z Hzz Hz)
        (er_eq_refl M A r))), Hhead.
Qed.

End RelationTrace.

Print Assumptions enrt_relation_lift.
Print Assumptions enrt_edges_denote.
Print Assumptions enrt_trace_denote.
