(** Exact native meaning of the bounded V-bar graph.  The minimum ranges
    over the values of the supplied tower, not over standard indices. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeCodingSyntax EANativeEvalTactics EAAckermannHierarchySyntax
  EAAckermannHierarchyTrace EAAckermannVBarSyntax.
Unset Implicit Arguments.

Definition eav_minimal M c w n B x t := eah_candidate M c w n x t /\
  forall s, er_order M s B -> eah_candidate M c w n x s -> er_order M t s.
Definition eav_graph M c w n B x v := exists t, er_order M t B /\
  er_successor M v t /\ eav_minimal M c w n B x t.

Section VBarSemantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eav_minimal_denote rho tc tw tn tB tx tt c w n B x t :
  er_term_denote M rho tc c -> er_term_denote M rho tw w -> er_term_denote M rho tn n ->
  er_term_denote M rho tB B -> er_term_denote M rho tx x -> er_term_denote M rho tt t ->
  (er_formula_denote M rho (eav_minimal_formula tc tw tn tB tx tt) <->
    eav_minimal M c w n B x t).
Proof.
  intros Hc Hw Hn HB Hx Ht. unfold eav_minimal_formula. rewrite (er_and_denote M classic).
  rewrite (eah_candidate_denote M classic HM rho tc tw tn tx tt c w n x t Hc Hw Hn Hx Ht).
  rewrite (enc_bounded_forall_denote M A rho tB _ B HB).
  assert (E : forall s, er_formula_denote M (er_extend M s rho)
    (Imp (eah_candidate_formula (ren_term S tc) (ren_term S tw) (ren_term S tn)
      (ren_term S tx) (Var 0)) (le (ren_term S tt) (Var 0))) <->
    (eah_candidate M c w n x s -> er_order M t s)).
  { intro s. cbn [er_formula_denote].
    rewrite (eah_candidate_denote M classic HM (er_extend M s rho)
      (ren_term S tc) (ren_term S tw) (ren_term S tn) (ren_term S tx) (Var 0)
      c w n x s ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
      ltac:(enc_eval A) ltac:(enc_eval A)),
      (er_le_values M A (er_extend M s rho) (ren_term S tt) (Var 0) t s
        ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eav_graph_denote rho tc tw tn tB tx tv c w n B x v :
  er_term_denote M rho tc c -> er_term_denote M rho tw w -> er_term_denote M rho tn n ->
  er_term_denote M rho tB B -> er_term_denote M rho tx x -> er_term_denote M rho tv v ->
  (er_formula_denote M rho (eav_formula tc tw tn tB tx tv) <->
    eav_graph M c w n B x v).
Proof.
  intros Hc Hw Hn HB Hx Hv. unfold eav_formula.
  rewrite (enc_bounded_exists_denote M classic A rho tB _ B HB).
  assert (E : forall t, er_formula_denote M (er_extend M t rho)
    (And (Eq (Var 0) (succ (ren_term S tv)))
      (eav_minimal_formula (ren_term S tc) (ren_term S tw) (ren_term S tn)
        (ren_term S tB) (ren_term S tx) (Var 0))) <->
    (er_successor M v t /\ eav_minimal M c w n B x t)).
  { intro t. rewrite (er_and_denote M classic),
      (enc_eq_value M A (er_extend M t rho) (Var 0) (succ (ren_term S tv)) t ltac:(enc_eval A)),
      (erv_unary M A (er_extend M t rho) 0 (ren_term S tv) v t ltac:(enc_eval A)),
      (eav_minimal_denote (er_extend M t rho) (ren_term S tc) (ren_term S tw)
        (ren_term S tn) (ren_term S tB) (ren_term S tx) (Var 0) c w n B x t
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eav_graph_proper c w n B x y v u : er_equality M x y -> er_equality M v u ->
  (eav_graph M c w n B x v <-> eav_graph M c w n B y u).
Proof.
  intros Ex Ev. unfold eav_graph, eav_minimal, eah_candidate.
  assert (E : forall t, er_order M t x <-> er_order M t y).
  { intro t. exact (er_order_proper M A t t x y (er_eq_refl M A t) Ex). }
  assert (F : forall t, er_successor M v t <-> er_successor M u t).
  { intro t. exact (er_unary_proper M A 0 v u t t Ev (er_eq_refl M A t)). }
  setoid_rewrite E. setoid_rewrite F. reflexivity.
Qed.

End VBarSemantics.

Print Assumptions eav_graph_denote.
Print Assumptions eav_graph_proper.
