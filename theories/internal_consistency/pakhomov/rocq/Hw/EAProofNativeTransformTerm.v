(** Exact arbitrary-model rows and closure of the frozen raw-term transform.
    Foreign function symbols remain present in this graph. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EARelationalSemantics
  EARelationalModelLaws EARelationalValueHelpers EANativeCodingSyntax EANativeEvalTactics
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofSyntaxTransformConstructors
  EAProofSyntaxTransformTables EAProofSyntaxTransformTerm EAProofNativeTransformValues.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_term_var M R r d C x y := exists n, er_order M n C /\
  eant_pvalue M eap_var_pattern (er_default M) (er_default M) n x /\ eant_variable M R r d n y.
Definition eant_term_const M C x y := exists f, er_order M f C /\
  eant_pvalue M eapt_fn0_pattern (er_default M) (er_default M) f x /\ er_equality M y x.
Definition eant_term_unary M table C x y := exists f a b,
  er_order M f C /\ er_order M a C /\ er_order M b C /\
  eant_pvalue M eapt_fn1_pattern a (er_default M) f x /\
  eant_pvalue M eapt_fn1_pattern b (er_default M) f y /\ eant_selected2 M table C a b.
Definition eant_term_binary M table C x y := exists f a b u v,
  er_order M f C /\ er_order M a C /\ er_order M b C /\ er_order M u C /\ er_order M v C /\
  eant_pvalue M eapt_fn2_pattern a u f x /\ eant_pvalue M eapt_fn2_pattern b v f y /\
  eant_selected2 M table C a b /\ eant_selected2 M table C u v.
Definition eant_term_step M R r d table C x y :=
  eant_term_var M R r d C x y \/ eant_term_const M C x y \/
  eant_term_unary M table C x y \/ eant_term_binary M table C x y.
Definition eant_term_closed M R r d table C := forall x y,
  er_order M x C -> er_order M y C -> eant_selected2 M table C x y -> eant_term_step M R r d table C x y.
Definition eant_term_diagram M R r d C limit x y := exists table,
  er_order M table limit /\ eant_selected2 M table C x y /\ eant_term_closed M R r d table C.

Section NativeTermTransform.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eant_term_var_denote rho R tr td tC tx ty r d C x y :
  er_term_denote M rho tr r -> er_term_denote M rho td d -> er_term_denote M rho tC C ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_term_var_case R tr td tC tx ty) <-> eant_term_var M R r d C x y).
Proof.
  intros Hr Hd HC Hx Hy. destruct (er_zero_total M A) as [z Hz]. unfold eapt_term_var_case.
  rewrite (eant_exists_denote M classic HM 1 rho tC C _ HC). cbn [eant_witnesses].
  assert (E : forall n, er_formula_denote M (er_extend M n rho)
    (And (eapt_pform eap_var_pattern zero zero (Var 0) (eapt_lift 1 tx))
      (eapt_apply R (eapt_lift 1 tr) (eapt_lift 1 td) (Var 0) (eapt_lift 1 ty))) <->
    eant_pvalue M eap_var_pattern (er_default M) (er_default M) n x /\ eant_variable M R r d n y).
  { intro n. rewrite (er_and_denote M classic),
      (eant_pform_denote M classic HM (er_extend M n rho) eap_var_pattern zero zero (Var 0) (eapt_lift 1 tx)
        z z n x Hz Hz ltac:(eant_eval A) ltac:(eant_eval A)),
      (eant_apply_denote M HM (er_extend M n rho) R (eapt_lift 1 tr) (eapt_lift 1 td) (Var 0) (eapt_lift 1 ty)
        r d n y ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eant_term_const_denote rho tC tx ty C x y : er_term_denote M rho tC C ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_term_const_case tC tx ty) <-> eant_term_const M C x y).
Proof.
  intros HC Hx Hy. destruct (er_zero_total M A) as [z Hz]. unfold eapt_term_const_case.
  rewrite (eant_exists_denote M classic HM 1 rho tC C _ HC). cbn [eant_witnesses].
  assert (E : forall f, er_formula_denote M (er_extend M f rho)
    (And (eapt_pform eapt_fn0_pattern zero zero (Var 0) (eapt_lift 1 tx))
      (Eq (eapt_lift 1 ty) (eapt_lift 1 tx))) <->
    eant_pvalue M eapt_fn0_pattern (er_default M) (er_default M) f x /\ er_equality M y x).
  { intro f. rewrite (er_and_denote M classic),
      (eant_pform_denote M classic HM (er_extend M f rho) eapt_fn0_pattern zero zero (Var 0) (eapt_lift 1 tx)
        z z f x Hz Hz ltac:(eant_eval A) ltac:(eant_eval A)),
      (er_eq_values M A (er_extend M f rho) (eapt_lift 1 ty) (eapt_lift 1 tx) y x ltac:(eant_eval A) ltac:(eant_eval A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eant_term_unary_denote rho tt tC tx ty table C x y :
  er_term_denote M rho tt table -> er_term_denote M rho tC C ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_term_unary_case tt tC tx ty) <-> eant_term_unary M table C x y).
Proof.
  intros Ht HC Hx Hy. destruct (er_zero_total M A) as [z Hz]. unfold eapt_term_unary_case.
  rewrite (eant_exists_denote M classic HM 3 rho tC C _ HC). cbn [eant_witnesses].
  assert (E : forall f a b, er_formula_denote M (er_extend M b (er_extend M a (er_extend M f rho)))
    (And (eapt_pform eapt_fn1_pattern (Var 1) zero (Var 2) (eapt_lift 3 tx))
      (And (eapt_pform eapt_fn1_pattern (Var 0) zero (Var 2) (eapt_lift 3 ty))
        (eapt_selected2 (eapt_lift 3 tt) (eapt_lift 3 tC) (Var 1) (Var 0)))) <->
    eant_pvalue M eapt_fn1_pattern a (er_default M) f x /\
    eant_pvalue M eapt_fn1_pattern b (er_default M) f y /\ eant_selected2 M table C a b).
  { intros f a b. rewrite !(er_and_denote M classic),
      (eant_pform_denote M classic HM (er_extend M b (er_extend M a (er_extend M f rho)))
        eapt_fn1_pattern (Var 1) zero (Var 2) (eapt_lift 3 tx) a z f x ltac:(eant_eval A) Hz ltac:(eant_eval A) ltac:(eant_eval A)),
      (eant_pform_denote M classic HM (er_extend M b (er_extend M a (er_extend M f rho)))
        eapt_fn1_pattern (Var 0) zero (Var 2) (eapt_lift 3 ty) b z f y ltac:(eant_eval A) Hz ltac:(eant_eval A) ltac:(eant_eval A)),
      (eant_selected2_denote M classic HM (er_extend M b (er_extend M a (er_extend M f rho)))
        (eapt_lift 3 tt) (eapt_lift 3 tC) (Var 1) (Var 0) table C a b
        ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)). reflexivity. }
  setoid_rewrite E. unfold eant_term_unary. split.
  - intros (f & Hf & a & Ha & b & Hb & H). exists f,a,b. auto.
  - intros (f & a & b & Hf & Ha & Hb & H). exists f. split; [exact Hf|].
    exists a. split; [exact Ha|]. exists b. auto.
Qed.

Theorem eant_term_binary_denote rho tt tC tx ty table C x y :
  er_term_denote M rho tt table -> er_term_denote M rho tC C ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_term_binary_case tt tC tx ty) <-> eant_term_binary M table C x y).
Proof.
  intros Ht HC Hx Hy. unfold eapt_term_binary_case.
  rewrite (eant_exists_denote M classic HM 5 rho tC C _ HC). cbn [eant_witnesses].
  assert (E : forall f a b u v, er_formula_denote M
    (er_extend M v (er_extend M u (er_extend M b (er_extend M a (er_extend M f rho)))))
    (And (eapt_pform eapt_fn2_pattern (Var 3) (Var 1) (Var 4) (eapt_lift 5 tx))
      (And (eapt_pform eapt_fn2_pattern (Var 2) (Var 0) (Var 4) (eapt_lift 5 ty))
        (And (eapt_selected2 (eapt_lift 5 tt) (eapt_lift 5 tC) (Var 3) (Var 2))
          (eapt_selected2 (eapt_lift 5 tt) (eapt_lift 5 tC) (Var 1) (Var 0))))) <->
    eant_pvalue M eapt_fn2_pattern a u f x /\ eant_pvalue M eapt_fn2_pattern b v f y /\
    eant_selected2 M table C a b /\ eant_selected2 M table C u v).
  { intros f a b u v. rewrite !(er_and_denote M classic),
      (eant_pform_denote M classic HM (er_extend M v (er_extend M u (er_extend M b (er_extend M a (er_extend M f rho)))))
        eapt_fn2_pattern (Var 3) (Var 1) (Var 4) (eapt_lift 5 tx) a u f x
        ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)),
      (eant_pform_denote M classic HM (er_extend M v (er_extend M u (er_extend M b (er_extend M a (er_extend M f rho)))))
        eapt_fn2_pattern (Var 2) (Var 0) (Var 4) (eapt_lift 5 ty) b v f y
        ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)),
      (eant_selected2_denote M classic HM (er_extend M v (er_extend M u (er_extend M b (er_extend M a (er_extend M f rho)))))
        (eapt_lift 5 tt) (eapt_lift 5 tC) (Var 3) (Var 2) table C a b
        ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)),
      (eant_selected2_denote M classic HM (er_extend M v (er_extend M u (er_extend M b (er_extend M a (er_extend M f rho)))))
        (eapt_lift 5 tt) (eapt_lift 5 tC) (Var 1) (Var 0) table C u v
        ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)). reflexivity. }
  setoid_rewrite E. unfold eant_term_binary. split.
  - intros (f & Hf & a & Ha & b & Hb & u & Hu & v & Hv & H). exists f,a,b,u,v.
    do 5 (split; [assumption|]). exact H.
  - intros (f & a & b & u & v & Hf & Ha & Hb & Hu & Hv & H).
    exists f. split; [exact Hf|]. exists a. split; [exact Ha|]. exists b. split; [exact Hb|].
    exists u. split; [exact Hu|]. exists v. auto.
Qed.

Theorem eant_term_step_denote rho R tr td tt tC tx ty r d table C x y :
  er_term_denote M rho tr r -> er_term_denote M rho td d -> er_term_denote M rho tt table ->
  er_term_denote M rho tC C -> er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_term_step_formula R tr td tt tC tx ty) <-> eant_term_step M R r d table C x y).
Proof.
  intros Hr Hd Ht HC Hx Hy. unfold eapt_term_step_formula. rewrite !(er_or_denote M classic),
    (eant_term_var_denote rho R tr td tC tx ty r d C x y Hr Hd HC Hx Hy),
    (eant_term_const_denote rho tC tx ty C x y HC Hx Hy),
    (eant_term_unary_denote rho tt tC tx ty table C x y Ht HC Hx Hy),
    (eant_term_binary_denote rho tt tC tx ty table C x y Ht HC Hx Hy). reflexivity.
Qed.

Theorem eant_term_graph_denote rho R tr td tx ty r d x y C limit :
  er_term_denote M rho tr r -> er_term_denote M rho td d ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  er_term_denote M rho (add tx ty) C ->
  er_term_denote M rho (exp2 (succ (eapt_square_term (add tx ty)))) limit ->
  (er_formula_denote M rho (eapt_term_graph R tr td tx ty) <-> eant_term_diagram M R r d C limit x y).
Proof.
  intros Hr Hd Hx Hy HC Hlimit. unfold eapt_term_graph.
  rewrite (enc_bounded_exists_denote M classic A rho (exp2 (succ (eapt_square_term (add tx ty)))) _ limit Hlimit).
  assert (E : forall table, er_formula_denote M (er_extend M table rho)
    (And (eapt_selected2 (Var 0) (eapt_lift 1 (add tx ty)) (eapt_lift 1 tx) (eapt_lift 1 ty))
      (bounded_forall (eapt_lift 1 (add tx ty))
        (bounded_forall (eapt_lift 2 (add tx ty))
          (Imp (eapt_selected2 (Var 2) (eapt_lift 3 (add tx ty)) (Var 1) (Var 0))
            (eapt_term_step_formula R (eapt_lift 3 tr) (eapt_lift 3 td)
              (Var 2) (eapt_lift 3 (add tx ty)) (Var 1) (Var 0)))))) <->
    eant_selected2 M table C x y /\ eant_term_closed M R r d table C).
  { intro table. rewrite (er_and_denote M classic),
      (eant_selected2_denote M classic HM (er_extend M table rho) (Var 0) (eapt_lift 1 (add tx ty))
        (eapt_lift 1 tx) (eapt_lift 1 ty) table C x y ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)),
      (enc_bounded_forall_denote M A (er_extend M table rho) (eapt_lift 1 (add tx ty)) _ C ltac:(eant_eval A)).
    assert (F : forall a, er_formula_denote M (er_extend M a (er_extend M table rho))
      (bounded_forall (eapt_lift 2 (add tx ty))
        (Imp (eapt_selected2 (Var 2) (eapt_lift 3 (add tx ty)) (Var 1) (Var 0))
          (eapt_term_step_formula R (eapt_lift 3 tr) (eapt_lift 3 td)
            (Var 2) (eapt_lift 3 (add tx ty)) (Var 1) (Var 0)))) <->
      forall b, er_order M b C -> eant_selected2 M table C a b -> eant_term_step M R r d table C a b).
    { intro a. rewrite (enc_bounded_forall_denote M A (er_extend M a (er_extend M table rho))
        (eapt_lift 2 (add tx ty)) _ C ltac:(eant_eval A)).
      assert (G : forall b, er_formula_denote M (er_extend M b (er_extend M a (er_extend M table rho)))
        (Imp (eapt_selected2 (Var 2) (eapt_lift 3 (add tx ty)) (Var 1) (Var 0))
          (eapt_term_step_formula R (eapt_lift 3 tr) (eapt_lift 3 td)
            (Var 2) (eapt_lift 3 (add tx ty)) (Var 1) (Var 0))) <->
        (eant_selected2 M table C a b -> eant_term_step M R r d table C a b)).
      { intro b. change ((er_formula_denote M (er_extend M b (er_extend M a (er_extend M table rho)))
          (eapt_selected2 (Var 2) (eapt_lift 3 (add tx ty)) (Var 1) (Var 0)) ->
          er_formula_denote M (er_extend M b (er_extend M a (er_extend M table rho)))
          (eapt_term_step_formula R (eapt_lift 3 tr) (eapt_lift 3 td)
            (Var 2) (eapt_lift 3 (add tx ty)) (Var 1) (Var 0))) <->
          (eant_selected2 M table C a b -> eant_term_step M R r d table C a b)).
        rewrite (eant_selected2_denote M classic HM (er_extend M b (er_extend M a (er_extend M table rho)))
          (Var 2) (eapt_lift 3 (add tx ty)) (Var 1) (Var 0) table C a b
          ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)),
          (eant_term_step_denote (er_extend M b (er_extend M a (er_extend M table rho)))
            R (eapt_lift 3 tr) (eapt_lift 3 td) (Var 2) (eapt_lift 3 (add tx ty)) (Var 1) (Var 0)
            r d table C a b ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)
            ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)). reflexivity. }
      setoid_rewrite G. reflexivity. }
    setoid_rewrite F. unfold eant_term_closed. split; intros [Hroot Hclosed]; split; [exact Hroot| |exact Hroot|].
    - intros a b Ha Hb. exact (Hclosed a Ha b Hb).
    - intros a Ha b Hb. exact (Hclosed a b Ha Hb). }
  setoid_rewrite E. reflexivity.
Qed.

End NativeTermTransform.
Print Assumptions eant_term_step_denote.
Print Assumptions eant_term_graph_denote.
