(** The least tower value strictly above x, followed by predecessor.
    All search quantifiers are bounded by the supplied trace resources. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAAckermannHierarchySyntax.
Unset Implicit Arguments.

Definition eav_minimal_formula c w n B x t :=
  And (eah_candidate_formula c w n x t)
    (bounded_forall B
      (Imp (eah_candidate_formula (ren_term S c) (ren_term S w) (ren_term S n)
         (ren_term S x) (Var 0)) (le (ren_term S t) (Var 0)))).
Definition eav_formula c w n B x v := bounded_exists B
  (And (Eq (Var 0) (succ (ren_term S v)))
    (eav_minimal_formula (ren_term S c) (ren_term S w) (ren_term S n)
      (ren_term S B) (ren_term S x) (Var 0))).
Definition eav_template := eav_formula (Var 2) (Var 3) (Var 4) (Var 5) (Var 0) (Var 1).

Theorem eav_minimal_delta0 c w n B x t :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA B = true -> term_wf TEA x = true -> term_wf TEA t = true ->
  delta0b TEA (eav_minimal_formula c w n B x t) = true.
Proof.
  intros Hc Hw Hn HB Hx Ht.
  pose proof (eah_candidate_delta0 c w n x t Hc Hw Hn Hx Ht) as H1.
  assert (H2 : delta0b TEA (eah_candidate_formula (ren_term S c) (ren_term S w)
    (ren_term S n) (ren_term S x) (Var 0)) = true).
  { apply eah_candidate_delta0; rewrite ?term_wf_ren; assumption || reflexivity. }
  apply delta0b_correct in H1 as [W1 B1]. apply delta0b_correct in H2 as [W2 B2].
  apply delta0b_correct. split.
  - unfold eav_minimal_formula. cbn [formula_wf And bounded_forall le].
    rewrite !term_wf_ren, W1, W2, HB, Ht. reflexivity.
  - apply arithmetic_bounded_and; [exact B1|]. apply bounded_forall_bounded, B_Imp;
      [exact B2|apply B_Rel2].
Qed.

Theorem eav_formula_delta0 c w n B x v :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA B = true -> term_wf TEA x = true -> term_wf TEA v = true ->
  delta0b TEA (eav_formula c w n B x v) = true.
Proof.
  intros Hc Hw Hn HB Hx Hv.
  assert (H : delta0b TEA (eav_minimal_formula (ren_term S c) (ren_term S w)
    (ren_term S n) (ren_term S B) (ren_term S x) (Var 0)) = true).
  { apply eav_minimal_delta0; rewrite ?term_wf_ren; assumption || reflexivity. }
  apply delta0b_correct in H as [W Bnd]. apply delta0b_correct. split.
  - apply bounded_exists_language; [exact HB|].
    cbn [formula_wf And succ term_wf]. now rewrite term_wf_ren, Hv, W.
  - apply bounded_exists_bounded, arithmetic_bounded_and; [apply B_Eq|exact Bnd].
Qed.

Theorem eav_minimal_scoped k c w n B x t :
  scoped_term k c = true -> scoped_term k w = true -> scoped_term k n = true ->
  scoped_term k B = true -> scoped_term k x = true -> scoped_term k t = true ->
  scoped k (eav_minimal_formula c w n B x t) = true.
Proof.
  intros Hc Hw Hn HB Hx Ht. unfold eav_minimal_formula. cbn [scoped And].
  rewrite (eah_candidate_scoped k c w n x t Hc Hw Hn Hx Ht).
  cbn [andb]. apply bounded_forall_scoped; [exact HB|]. cbn [scoped].
  assert (HC : scoped (S k) (eah_candidate_formula (ren_term S c) (ren_term S w)
    (ren_term S n) (ren_term S x) (Var 0)) = true).
  { apply eah_candidate_scoped; rewrite ?arithmetic_scoped_lift; assumption || reflexivity. }
  rewrite HC. cbn [andb le scoped scoped_term]. now rewrite arithmetic_scoped_lift, Ht.
Qed.

Theorem eav_formula_scoped k c w n B x v :
  scoped_term k c = true -> scoped_term k w = true -> scoped_term k n = true ->
  scoped_term k B = true -> scoped_term k x = true -> scoped_term k v = true ->
  scoped k (eav_formula c w n B x v) = true.
Proof.
  intros Hc Hw Hn HB Hx Hv. apply bounded_exists_scoped; [exact HB|].
  cbn [scoped And succ scoped_term]. rewrite arithmetic_scoped_lift, Hv. cbn [andb].
  apply eav_minimal_scoped; rewrite ?arithmetic_scoped_lift; assumption || reflexivity.
Qed.

Theorem eav_template_delta0 : delta0b TEA eav_template = true.
Proof. reflexivity. Qed.
Theorem eav_template_scoped : scoped 6 eav_template = true.
Proof. reflexivity. Qed.

Print Assumptions eav_formula_delta0.
Print Assumptions eav_formula_scoped.
Print Assumptions eav_template_delta0.
