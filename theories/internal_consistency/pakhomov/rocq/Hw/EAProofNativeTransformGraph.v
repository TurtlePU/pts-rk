(** Valuation-independent native acceptance of the literal term-transform
    graph, retaining its exact numerical diagram bounds. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofSyntaxTransformConstructors
  EAProofSyntaxTransformTables EAProofSyntaxTransformTerm EAProofSyntaxTransformTermInstances
  EAProofNativeSyntaxPatterns EAProofNativeTransformValues EAProofNativeTransformTerm.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_term_transform M R r d x y := er_formula_denote M (enc_values M [r;d;x;y])
  (eapt_term_graph R (Var 0) (Var 1) (Var 2) (Var 3)).
Definition eant_unary_pgraph M p a c := er_formula_denote M (enc_values M [a;c])
  (eapt_pform p (Var 0) zero zero (Var 1)).
Definition eant_lift_graph M amount source output := exists z, er_zero M z /\
  eant_term_transform M eapt_lift_variable z amount source output.

Section NativeTransformGraph.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eant_term_transform_denote rho R tr td tx ty r d x y :
  er_term_denote M rho tr r -> er_term_denote M rho td d ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (eapt_term_graph R tr td tx ty) <-> eant_term_transform M R r d x y).
Proof.
  intros Hr Hd Hx Hy. destruct (er_binary_total M A 0 x y) as [C HC],
    (er_unary_total M A 0 C) as [sc Hsc], (er_binary_total M A 1 sc sc) as [sq Hsq],
    (er_unary_total M A 0 sq) as [ssq Hssq], (er_unary_total M A 1 ssq) as [limit Hlimit].
  assert (Hcap : er_term_denote M rho (exp2 (succ (eapt_square_term (add tx ty)))) limit).
  { unfold eapt_square_term. enc_eval A. }
  rewrite (eant_term_graph_denote M classic HM rho R tr td tx ty r d x y C limit
    Hr Hd Hx Hy ltac:(enc_eval A) Hcap).
  unfold eant_term_transform. symmetry. apply (eant_term_graph_denote M classic HM (enc_values M [r;d;x;y])
    R (Var 0) (Var 1) (Var 2) (Var 3) r d x y C limit);
    unfold eapt_square_term; enc_eval A.
Qed.

Theorem eant_term_transform_diagram R r d x y : eant_term_transform M R r d x y ->
  exists C limit, er_addition M x y C /\
    er_term_denote M (enc_values M [C]) (exp2 (succ (eapt_square_term (Var 0)))) limit /\
    eant_term_diagram M R r d C limit x y.
Proof.
  intro H. destruct (er_binary_total M A 0 x y) as [C HC],
    (er_unary_total M A 0 C) as [sc Hsc], (er_binary_total M A 1 sc sc) as [sq Hsq],
    (er_unary_total M A 0 sq) as [ssq Hssq], (er_unary_total M A 1 ssq) as [limit Hlimit].
  exists C,limit. split; [exact HC|]. split; [unfold eapt_square_term; enc_eval A|].
  apply (proj1 (eant_term_graph_denote M classic HM (enc_values M [r;d;x;y]) R (Var 0) (Var 1) (Var 2) (Var 3)
    r d x y C limit ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
    ltac:(enc_eval A) ltac:(unfold eapt_square_term; enc_eval A))). exact H.
Qed.

Theorem eant_unary_pgraph_denote rho p ta tc a c : er_term_denote M rho ta a -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eapt_pform p ta zero zero tc) <-> eant_unary_pgraph M p a c).
Proof.
  intros Ha Hc. destruct (er_zero_total M A) as [z Hz].
  rewrite (eant_pform_denote M classic HM rho p ta zero zero tc a z z c Ha Hz Hz Hc).
  unfold eant_unary_pgraph. symmetry. apply eant_pform_denote; enc_eval A.
Qed.

Theorem eant_lift_graph_denote rho ta tx ty amount source output :
  er_term_denote M rho ta amount -> er_term_denote M rho tx source -> er_term_denote M rho ty output ->
  (er_formula_denote M rho (eapt_lift_term_formula ta tx ty) <-> eant_lift_graph M amount source output).
Proof.
  intros Ha Hx Hy. split.
  - intro H. destruct (er_zero_total M A) as [z Hz]. exists z. split; [exact Hz|].
    exact (proj1 (eant_term_transform_denote rho eapt_lift_variable zero ta tx ty z amount source output Hz Ha Hx Hy) H).
  - intros [z [Hz H]]. exact (proj2 (eant_term_transform_denote rho eapt_lift_variable zero ta tx ty z amount source output Hz Ha Hx Hy) H).
Qed.

End NativeTransformGraph.
Print Assumptions eant_term_transform_denote.
Print Assumptions eant_term_transform_diagram.
Print Assumptions eant_lift_graph_denote.
