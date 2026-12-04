(** Native local clauses of the unchanged binder-aware formula transform.
    The All case advances the model-valued binding depth by successor. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EARelationalSemantics
  EARelationalModelLaws EARelationalValueHelpers EANativeCodingSyntax EANativeEvalTactics
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofSyntaxTransformConstructors
  EAProofSyntaxTransformTables EAProofSyntaxTransformTerm EAProofSyntaxTransformFormula
  EAProofNativeSyntaxPatterns EAProofNativeTransformValues EAProofNativeTransformTerm EAProofNativeTransformGraph.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_formula_child M (terms : bool) R r d table C x y :=
  if terms then eant_term_transform M R r d x y else eant_selected3 M table C d x y.
Definition eant_next M (binder : bool) d next := if binder then er_successor M d next else er_equality M d next.
Definition eant_next_selected M binder table C d x y := exists next,
  eant_next M binder d next /\ er_order M next C /\ eant_selected3 M table C next x y.
Definition eant_formula_binary M terms p R r d table C x y := exists a b u v,
  er_order M a C /\ er_order M b C /\ er_order M u C /\ er_order M v C /\
  eas_binary_graph M p a u x /\ eas_binary_graph M p b v y /\
  eant_formula_child M terms R r d table C a b /\ eant_formula_child M terms R r d table C u v.
Definition eant_formula_unary M binder p table C d x y := exists a b,
  er_order M a C /\ er_order M b C /\ eant_unary_pgraph M p a x /\ eant_unary_pgraph M p b y /\
  eant_next_selected M binder table C d a b.
Definition eant_formula_step M R r d table C x y :=
  eant_formula_binary M true eap_eq_pattern R r d table C x y \/
  eant_formula_binary M true eap_mem_pattern R r d table C x y \/
  eant_formula_binary M false eap_imp_pattern R r d table C x y \/
  eant_formula_unary M false eap_not_pattern table C d x y \/
  eant_formula_unary M true eap_all_pattern table C d x y.
Definition eant_formula_closed M R r table C := forall d x y,
  er_order M d C -> er_order M x C -> er_order M y C ->
  eant_selected3 M table C d x y -> eant_formula_step M R r d table C x y.
Definition eant_formula_diagram M R r d C limit x y := exists table,
  er_order M table limit /\ eant_selected3 M table C d x y /\ eant_formula_closed M R r table C.

Section NativeFormulaTransform.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eant_formula_child_denote rho terms R tr td tt tC tx ty r d table C x y :
  er_term_denote M rho tr r -> er_term_denote M rho td d -> er_term_denote M rho tt table ->
  er_term_denote M rho tC C -> er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_formula_child terms R tr td tt tC tx ty) <->
    eant_formula_child M terms R r d table C x y).
Proof.
  intros Hr Hd Ht HC Hx Hy. destruct terms; [apply eant_term_transform_denote|apply eant_selected3_denote]; assumption.
Qed.

Lemma eant_next_denote rho binder td d next : er_term_denote M rho td d ->
  (er_term_denote M rho (eapt_next_depth binder td) next <-> eant_next M binder d next).
Proof.
  intro Hd. destruct binder; [apply erv_unary; assumption|]. split.
  - intro H. exact (er_term_unique M A rho td d next Hd H).
  - intro E. exact (proj1 (er_term_output_proper M A rho td d next E) Hd).
Qed.
Lemma eant_selected3_depth_proper table C d d' x y : er_equality M d d' ->
  (eant_selected3 M table C d x y <-> eant_selected3 M table C d' x y).
Proof.
  intro E. pose (rho := enc_values M [table;C;d;x;y]).
  assert (Hd' : er_term_denote M rho (Var 2) d').
  { exact (proj1 (er_term_output_proper M A rho (Var 2) d d' E) ltac:(enc_eval A)). }
  rewrite <- (eant_selected3_denote M classic HM rho (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)
    table C d x y ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (eant_selected3_denote M classic HM rho (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)
    table C d' x y ltac:(enc_eval A) ltac:(enc_eval A) Hd' ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity.
Qed.

Theorem eant_next_selected_denote rho binder tt tC td tx ty table C d x y :
  er_term_denote M rho tt table -> er_term_denote M rho tC C -> er_term_denote M rho td d ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (And (le (eapt_next_depth binder td) tC)
    (eapt_selected3 tt tC (eapt_next_depth binder td) tx ty)) <-> eant_next_selected M binder table C d x y).
Proof.
  intros Ht HC Hd Hx Hy. destruct (er_term_total M A rho (eapt_next_depth binder td)) as [next Hnext].
  rewrite (er_and_denote M classic),
    (er_le_values M A rho (eapt_next_depth binder td) tC next C Hnext HC),
    (eant_selected3_denote M classic HM rho tt tC (eapt_next_depth binder td) tx ty table C next x y Ht HC Hnext Hx Hy).
  unfold eant_next_selected. split.
  - intro H. exists next. split; [exact (proj1 (eant_next_denote rho binder td d next Hd) Hnext)|exact H].
  - intros [next' [Hnext' [Hbound Hsel]]].
    pose proof (er_term_unique M A rho (eapt_next_depth binder td) next next' Hnext
      (proj2 (eant_next_denote rho binder td d next' Hd) Hnext')) as E. split.
    + exact (proj2 (er_order_proper M A next next' C C E (er_eq_refl M A C)) Hbound).
    + exact (proj2 (eant_selected3_depth_proper table C next next' x y E) Hsel).
Qed.

Theorem eant_formula_binary_denote rho terms p R tr td tt tC tx ty r d table C x y :
  er_term_denote M rho tr r -> er_term_denote M rho td d -> er_term_denote M rho tt table ->
  er_term_denote M rho tC C -> er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_formula_binary_case terms p R tr td tt tC tx ty) <->
    eant_formula_binary M terms p R r d table C x y).
Proof.
  intros Hr Hd Ht HC Hx Hy. unfold eapt_formula_binary_case.
  rewrite (eant_exists_denote M classic HM 4 rho tC C _ HC). cbn [eant_witnesses].
  assert (E : forall a b u v, er_formula_denote M (er_extend M v (er_extend M u (er_extend M b (er_extend M a rho))))
    (And (eapt_pform p (Var 3) (Var 1) zero (eapt_lift 4 tx))
      (And (eapt_pform p (Var 2) (Var 0) zero (eapt_lift 4 ty))
        (And (eapt_formula_child terms R (eapt_lift 4 tr) (eapt_lift 4 td) (eapt_lift 4 tt) (eapt_lift 4 tC) (Var 3) (Var 2))
          (eapt_formula_child terms R (eapt_lift 4 tr) (eapt_lift 4 td) (eapt_lift 4 tt) (eapt_lift 4 tC) (Var 1) (Var 0))))) <->
    eas_binary_graph M p a u x /\ eas_binary_graph M p b v y /\
      eant_formula_child M terms R r d table C a b /\ eant_formula_child M terms R r d table C u v).
  { intros a b u v. rewrite !(er_and_denote M classic),
      (eas_binary_graph_denote M classic HM (er_extend M v (er_extend M u (er_extend M b (er_extend M a rho))))
        p (Var 3) (Var 1) (eapt_lift 4 tx) a u x ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)),
      (eas_binary_graph_denote M classic HM (er_extend M v (er_extend M u (er_extend M b (er_extend M a rho))))
        p (Var 2) (Var 0) (eapt_lift 4 ty) b v y ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)),
      (eant_formula_child_denote (er_extend M v (er_extend M u (er_extend M b (er_extend M a rho))))
        terms R (eapt_lift 4 tr) (eapt_lift 4 td) (eapt_lift 4 tt) (eapt_lift 4 tC) (Var 3) (Var 2)
        r d table C a b ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)),
      (eant_formula_child_denote (er_extend M v (er_extend M u (er_extend M b (er_extend M a rho))))
        terms R (eapt_lift 4 tr) (eapt_lift 4 td) (eapt_lift 4 tt) (eapt_lift 4 tC) (Var 1) (Var 0)
        r d table C u v ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)). reflexivity. }
  setoid_rewrite E. unfold eant_formula_binary. split.
  - intros (a & Ha & b & Hb & u & Hu & v & Hv & H). exists a,b,u,v. do 4 (split; [assumption|]). exact H.
  - intros (a & b & u & v & Ha & Hb & Hu & Hv & H).
    exists a. split; [exact Ha|]. exists b. split; [exact Hb|]. exists u. split; [exact Hu|]. exists v. auto.
Qed.

Theorem eant_formula_unary_denote rho binder p tt tC td tx ty table C d x y :
  er_term_denote M rho tt table -> er_term_denote M rho tC C -> er_term_denote M rho td d ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_formula_unary_case binder p tt tC td tx ty) <->
    eant_formula_unary M binder p table C d x y).
Proof.
  intros Ht HC Hd Hx Hy. unfold eapt_formula_unary_case.
  rewrite (eant_exists_denote M classic HM 2 rho tC C _ HC). cbn [eant_witnesses].
  assert (E : forall a b, er_formula_denote M (er_extend M b (er_extend M a rho))
    (And (eapt_pform p (Var 1) zero zero (eapt_lift 2 tx))
      (And (eapt_pform p (Var 0) zero zero (eapt_lift 2 ty))
        (And (le (eapt_next_depth binder (eapt_lift 2 td)) (eapt_lift 2 tC))
          (eapt_selected3 (eapt_lift 2 tt) (eapt_lift 2 tC)
            (eapt_next_depth binder (eapt_lift 2 td)) (Var 1) (Var 0))))) <->
    eant_unary_pgraph M p a x /\ eant_unary_pgraph M p b y /\ eant_next_selected M binder table C d a b).
  { intros a b. rewrite (er_and_denote M classic), (er_and_denote M classic),
      (eant_unary_pgraph_denote M classic HM (er_extend M b (er_extend M a rho)) p (Var 1) (eapt_lift 2 tx)
        a x ltac:(eant_eval A) ltac:(eant_eval A)),
      (eant_unary_pgraph_denote M classic HM (er_extend M b (er_extend M a rho)) p (Var 0) (eapt_lift 2 ty)
        b y ltac:(eant_eval A) ltac:(eant_eval A)),
      (eant_next_selected_denote (er_extend M b (er_extend M a rho)) binder (eapt_lift 2 tt) (eapt_lift 2 tC)
        (eapt_lift 2 td) (Var 1) (Var 0) table C d a b ltac:(eant_eval A) ltac:(eant_eval A)
        ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)). reflexivity. }
  setoid_rewrite E. unfold eant_formula_unary. split.
  - intros (a & Ha & b & Hb & H). exists a,b. auto.
  - intros (a & b & Ha & Hb & H). exists a. split; [exact Ha|]. exists b. auto.
Qed.

Theorem eant_formula_step_denote rho R tr td tt tC tx ty r d table C x y :
  er_term_denote M rho tr r -> er_term_denote M rho td d -> er_term_denote M rho tt table ->
  er_term_denote M rho tC C -> er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_formula_step_formula R tr td tt tC tx ty) <-> eant_formula_step M R r d table C x y).
Proof.
  intros Hr Hd Ht HC Hx Hy. unfold eapt_formula_step_formula. rewrite !(er_or_denote M classic),
    (eant_formula_binary_denote rho true eap_eq_pattern R tr td tt tC tx ty r d table C x y Hr Hd Ht HC Hx Hy),
    (eant_formula_binary_denote rho true eap_mem_pattern R tr td tt tC tx ty r d table C x y Hr Hd Ht HC Hx Hy),
    (eant_formula_binary_denote rho false eap_imp_pattern R tr td tt tC tx ty r d table C x y Hr Hd Ht HC Hx Hy),
    (eant_formula_unary_denote rho false eap_not_pattern tt tC td tx ty table C d x y Ht HC Hd Hx Hy),
    (eant_formula_unary_denote rho true eap_all_pattern tt tC td tx ty table C d x y Ht HC Hd Hx Hy). reflexivity.
Qed.

End NativeFormulaTransform.
Print Assumptions eant_formula_binary_denote.
Print Assumptions eant_formula_unary_denote.
Print Assumptions eant_formula_step_denote.
