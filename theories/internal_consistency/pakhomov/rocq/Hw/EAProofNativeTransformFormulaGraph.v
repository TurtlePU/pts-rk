(** Exact native closure-table meaning of the frozen formula transformation.
    Its source H-language guard, cube bound and binder-depth coordinates are
    retained literally; no standard decoding is used. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EARelationalSemantics
  EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EAProofSyntaxH EAProofSyntaxTransformTables EAProofSyntaxTransformTerm EAProofSyntaxTransformFormula
  EAProofNativeSyntaxTyping EAProofNativeTransformValues EAProofNativeTransformFormula.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint eant_foralls k C p := match k with
  | O => p | S j => bounded_forall C (eant_foralls j (ren_term S C) p) end.
Fixpoint eant_universals M k C rho p : Prop := match k with
  | O => er_formula_denote M rho p
  | S j => forall x, er_order M x C -> eant_universals M j C (er_extend M x rho) p end.
Definition eant_formula_transform M R r d x y := er_formula_denote M (enc_values M [r;d;x;y])
  (eapt_formula_graph R (Var 0) (Var 1) (Var 2) (Var 3)).

Section NativeFormulaDiagram.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eant_foralls_denote k rho tC C p : er_term_denote M rho tC C ->
  (er_formula_denote M rho (eant_foralls k tC p) <-> eant_universals M k C rho p).
Proof.
  revert rho tC. induction k; intros rho tC HC; cbn [eant_foralls eant_universals]; [reflexivity|].
  rewrite (enc_bounded_forall_denote M A rho tC _ C HC).
  setoid_rewrite (fun x => IHk (er_extend M x rho) (ren_term S tC) ltac:(enc_eval A)). reflexivity.
Qed.

Theorem eant_formula_diagram_denote rho R tr td tx ty r d x y C limit :
  er_term_denote M rho tr r -> er_term_denote M rho td d ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  er_term_denote M rho (add (add td tx) ty) C ->
  er_term_denote M rho (exp2 (succ (eapt_cube_term (add (add td tx) ty)))) limit ->
  (er_formula_denote M rho (eapt_formula_diagram_formula R tr td tx ty) <->
    eant_formula_diagram M R r d C limit x y).
Proof.
  intros Hr Hd Hx Hy HC Hlimit. unfold eapt_formula_diagram_formula.
  rewrite (enc_bounded_exists_denote M classic A rho (exp2 (succ (eapt_cube_term (add (add td tx) ty)))) _ limit Hlimit).
  assert (E : forall table, er_formula_denote M (er_extend M table rho)
    (And (eapt_selected3 (Var 0) (eapt_lift 1 (add (add td tx) ty)) (eapt_lift 1 td) (eapt_lift 1 tx) (eapt_lift 1 ty))
      (eant_foralls 3 (eapt_lift 1 (add (add td tx) ty))
        (Imp (eapt_selected3 (Var 3) (eapt_lift 4 (add (add td tx) ty)) (Var 2) (Var 1) (Var 0))
          (eapt_formula_step_formula R (eapt_lift 4 tr) (Var 2)
            (Var 3) (eapt_lift 4 (add (add td tx) ty)) (Var 1) (Var 0))))) <->
    eant_selected3 M table C d x y /\ eant_formula_closed M R r table C).
  { intro table. rewrite (er_and_denote M classic),
      (eant_selected3_denote M classic HM (er_extend M table rho) (Var 0)
        (eapt_lift 1 (add (add td tx) ty)) (eapt_lift 1 td) (eapt_lift 1 tx) (eapt_lift 1 ty)
        table C d x y ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)),
      (eant_foralls_denote 3 (er_extend M table rho) (eapt_lift 1 (add (add td tx) ty)) C _ ltac:(eant_eval A)).
    cbn [eant_universals].
    assert (F : forall k a b, er_formula_denote M (er_extend M b (er_extend M a (er_extend M k (er_extend M table rho))))
      (Imp (eapt_selected3 (Var 3) (eapt_lift 4 (add (add td tx) ty)) (Var 2) (Var 1) (Var 0))
        (eapt_formula_step_formula R (eapt_lift 4 tr) (Var 2)
          (Var 3) (eapt_lift 4 (add (add td tx) ty)) (Var 1) (Var 0))) <->
      (eant_selected3 M table C k a b -> eant_formula_step M R r k table C a b)).
    { intros k a b. change ((er_formula_denote M (er_extend M b (er_extend M a (er_extend M k (er_extend M table rho))))
        (eapt_selected3 (Var 3) (eapt_lift 4 (add (add td tx) ty)) (Var 2) (Var 1) (Var 0)) ->
        er_formula_denote M (er_extend M b (er_extend M a (er_extend M k (er_extend M table rho))))
        (eapt_formula_step_formula R (eapt_lift 4 tr) (Var 2)
          (Var 3) (eapt_lift 4 (add (add td tx) ty)) (Var 1) (Var 0))) <->
        (eant_selected3 M table C k a b -> eant_formula_step M R r k table C a b)).
      rewrite (eant_selected3_denote M classic HM (er_extend M b (er_extend M a (er_extend M k (er_extend M table rho))))
        (Var 3) (eapt_lift 4 (add (add td tx) ty)) (Var 2) (Var 1) (Var 0) table C k a b
        ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)),
        (eant_formula_step_denote M classic HM (er_extend M b (er_extend M a (er_extend M k (er_extend M table rho))))
          R (eapt_lift 4 tr) (Var 2) (Var 3) (eapt_lift 4 (add (add td tx) ty)) (Var 1) (Var 0)
          r k table C a b ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)
          ltac:(eant_eval A) ltac:(eant_eval A) ltac:(eant_eval A)). reflexivity. }
    setoid_rewrite F. unfold eant_formula_closed. split; intros [Hroot Hclosed]; split; [exact Hroot| |exact Hroot|].
    - intros k a b Hk Ha Hb. exact (Hclosed k Hk a Ha b Hb).
    - intros k Hk a Ha b Hb. exact (Hclosed k a b Hk Ha Hb). }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eant_formula_graph_denote rho R tr td tx ty r d x y C limit :
  er_term_denote M rho tr r -> er_term_denote M rho td d ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  er_term_denote M rho (add (add td tx) ty) C ->
  er_term_denote M rho (exp2 (succ (eapt_cube_term (add (add td tx) ty)))) limit ->
  (er_formula_denote M rho (eapt_formula_graph R tr td tx ty) <->
    eas_h_typed M false x /\ eant_formula_diagram M R r d C limit x y).
Proof.
  intros Hr Hd Hx Hy HC Hlimit. unfold eapt_formula_graph. rewrite (er_and_denote M classic),
    (eas_h_typed_denote M classic HM rho false tx x Hx),
    (eant_formula_diagram_denote rho R tr td tx ty r d x y C limit Hr Hd Hx Hy HC Hlimit). reflexivity.
Qed.

Theorem eant_formula_transform_denote rho R tr td tx ty r d x y :
  er_term_denote M rho tr r -> er_term_denote M rho td d ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_formula_graph R tr td tx ty) <-> eant_formula_transform M R r d x y).
Proof.
  intros Hr Hd Hx Hy. destruct (er_binary_total M A 0 d x) as [dx Hdx],
    (er_binary_total M A 0 dx y) as [C HC], (er_unary_total M A 0 C) as [sc Hsc],
    (er_binary_total M A 1 sc sc) as [sq Hsq], (er_binary_total M A 1 sq sc) as [cu Hcu],
    (er_unary_total M A 0 cu) as [scu Hscu], (er_unary_total M A 1 scu) as [limit Hlimit].
  rewrite (eant_formula_graph_denote rho R tr td tx ty r d x y C limit Hr Hd Hx Hy
    ltac:(enc_eval A) ltac:(unfold eapt_cube_term,eapt_square_term; enc_eval A)).
  unfold eant_formula_transform. symmetry. apply (eant_formula_graph_denote (enc_values M [r;d;x;y])
    R (Var 0) (Var 1) (Var 2) (Var 3) r d x y C limit);
    unfold eapt_cube_term,eapt_square_term; enc_eval A.
Qed.

Theorem eant_formula_transform_diagram R r d x y : eant_formula_transform M R r d x y ->
  eas_h_typed M false x /\ exists dx C limit,
    er_addition M d x dx /\ er_addition M dx y C /\
    er_term_denote M (enc_values M [C]) (exp2 (succ (eapt_cube_term (Var 0)))) limit /\
    eant_formula_diagram M R r d C limit x y.
Proof.
  intro H. destruct (er_binary_total M A 0 d x) as [dx Hdx],
    (er_binary_total M A 0 dx y) as [C HC], (er_unary_total M A 0 C) as [sc Hsc],
    (er_binary_total M A 1 sc sc) as [sq Hsq], (er_binary_total M A 1 sq sc) as [cu Hcu],
    (er_unary_total M A 0 cu) as [scu Hscu], (er_unary_total M A 1 scu) as [limit Hlimit].
  apply (proj1 (eant_formula_graph_denote (enc_values M [r;d;x;y])
    R (Var 0) (Var 1) (Var 2) (Var 3) r d x y C limit ltac:(enc_eval A) ltac:(enc_eval A)
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
    ltac:(unfold eapt_cube_term,eapt_square_term; enc_eval A))) in H as [Htyped Hdiagram].
  split; [exact Htyped|]. exists dx,C,limit. split; [exact Hdx|]. split; [exact HC|]. split; [|exact Hdiagram].
  unfold eapt_cube_term,eapt_square_term. enc_eval A.
Qed.

End NativeFormulaDiagram.
Print Assumptions eant_formula_diagram_denote.
Print Assumptions eant_formula_graph_denote.
Print Assumptions eant_formula_transform_denote.
Print Assumptions eant_formula_transform_diagram.
