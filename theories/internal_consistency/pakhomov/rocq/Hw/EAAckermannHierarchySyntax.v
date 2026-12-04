(** Tower values and least-level candidates, in the unchanged EA language.
    A tower value is a cardinal bound for a hierarchy domain; it is not the
    Ackermann code of that domain as a set. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas.
Unset Implicit Arguments.

Definition eah_level_formula c w n t := bounded_exists n
  (field_formula (ren_term S c) (ren_term S w) (Var 0) (ren_term S t)).
Definition eah_candidate_formula c w n x t :=
  And (eah_level_formula c w n t) (Not (le t x)).
Definition eah_candidate_template :=
  eah_candidate_formula (Var 1) (Var 2) (Var 3) (Var 4) (Var 0).

Theorem eah_level_delta0 c w n t :
  term_wf TEA c = true -> term_wf TEA w = true ->
  term_wf TEA n = true -> term_wf TEA t = true ->
  delta0b TEA (eah_level_formula c w n t) = true.
Proof.
  intros Hc Hw Hn Ht. apply delta0b_correct. split.
  - apply bounded_exists_language; [exact Hn|].
    apply field_formula_language; rewrite ?term_wf_ren; assumption || reflexivity.
  - apply bounded_exists_bounded, field_formula_bounded.
Qed.

Theorem eah_level_scoped k c w n t : scoped_term k c = true ->
  scoped_term k w = true -> scoped_term k n = true -> scoped_term k t = true ->
  scoped k (eah_level_formula c w n t) = true.
Proof.
  intros Hc Hw Hn Ht. apply bounded_exists_scoped; [exact Hn|].
  apply field_formula_scoped; rewrite ?arithmetic_scoped_lift; assumption || reflexivity.
Qed.

Theorem eah_candidate_delta0 c w n x t :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA x = true -> term_wf TEA t = true ->
  delta0b TEA (eah_candidate_formula c w n x t) = true.
Proof.
  intros Hc Hw Hn Hx Ht. pose proof (eah_level_delta0 c w n t Hc Hw Hn Ht) as H.
  apply delta0b_correct in H as [W B]. apply delta0b_correct. split.
  - unfold eah_candidate_formula. cbn [And le formula_wf]. now rewrite W, Hx, Ht.
  - apply arithmetic_bounded_and; [exact B|apply B_Not, B_Rel2].
Qed.

Theorem eah_candidate_template_delta0 : delta0b TEA eah_candidate_template = true.
Proof. reflexivity. Qed.

Theorem eah_candidate_scoped k c w n x t : scoped_term k c = true ->
  scoped_term k w = true -> scoped_term k n = true -> scoped_term k x = true ->
  scoped_term k t = true -> scoped k (eah_candidate_formula c w n x t) = true.
Proof.
  intros Hc Hw Hn Hx Ht. unfold eah_candidate_formula. cbn [scoped And le].
  rewrite (eah_level_scoped k c w n t Hc Hw Hn Ht), Ht, Hx. reflexivity.
Qed.

Print Assumptions eah_level_delta0.
Print Assumptions eah_level_scoped.
Print Assumptions eah_candidate_template_delta0.
