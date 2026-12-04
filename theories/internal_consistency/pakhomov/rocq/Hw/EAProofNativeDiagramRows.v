(** Bounded unions and root insertion for native syntax diagrams.  These
    are actual Delta0 bit-comprehension instances in the original EA model. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativeCodingSyntax EANativeEvalTactics
  EAAckermannSyntax EAAckermannBits EABoundedBooleanRows.
Import ListNotations.
Unset Implicit Arguments.

Definition ead_merge_formula (root : bool) cap1 tab1 cap2 tab2 c x :=
  Or (And (le x cap1) (eaa_member_formula x tab1))
    (Or (And (le x cap2) (eaa_member_formula x tab2))
      (if root then Eq x c else Not (Eq x x))).
Definition ead_merge_template root :=
  ead_merge_formula root (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 0).
Definition ead_selected M root cap1 tab1 cap2 tab2 c x :=
  (er_order M x cap1 /\ eaa_member M x tab1) \/
  (er_order M x cap2 /\ eaa_member M x tab2) \/
  (root = true /\ er_equality M x c).
Definition ead_subtable M cap small large := forall x,
  er_order M x cap -> eaa_member M x small -> eaa_member M x large.

Theorem ead_merge_delta0 root : delta0b TEA (ead_merge_template root) = true.
Proof. destruct root; reflexivity. Qed.
Theorem ead_merge_scoped root : scoped 6 (ead_merge_template root) = true.
Proof. destruct root; reflexivity. Qed.

Section Rows.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ead_merge_denote root cap1 tab1 cap2 tab2 c x :
  er_formula_denote M (er_extend M x (enc_values M [cap1;tab1;cap2;tab2;c]))
    (ead_merge_template root) <-> ead_selected M root cap1 tab1 cap2 tab2 c x.
Proof.
  unfold ead_merge_template, ead_merge_formula, ead_selected.
  rewrite (er_or_denote M classic), (er_and_denote M classic),
    (er_or_denote M classic), (er_and_denote M classic).
  pose (rho := er_extend M x (enc_values M [cap1;tab1;cap2;tab2;c])). fold rho.
  rewrite (er_le_values M A rho (Var 0) (Var 1) x cap1 ltac:(enc_eval A) ltac:(enc_eval A)),
    (eaa_member_denote M classic HM rho (Var 0) (Var 2) x tab1 ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_le_values M A rho (Var 0) (Var 3) x cap2 ltac:(enc_eval A) ltac:(enc_eval A)),
    (eaa_member_denote M classic HM rho (Var 0) (Var 4) x tab2 ltac:(enc_eval A) ltac:(enc_eval A)).
  destruct root.
  - rewrite (er_eq_values M A rho (Var 0) (Var 5) x c ltac:(enc_eval A) ltac:(enc_eval A)). tauto.
  - assert (E : er_formula_denote M rho (Not (Eq (Var 0) (Var 0))) <-> False).
    { change (~er_formula_denote M rho (Eq (Var 0) (Var 0)) <-> False).
      rewrite (er_eq_values M A rho (Var 0) (Var 0) x x ltac:(enc_eval A) ltac:(enc_eval A)).
      pose proof (er_eq_refl M A x). tauto. }
    rewrite E. intuition discriminate.
Qed.

Lemma ead_selected_bound root cap1 tab1 cap2 tab2 c x :
  er_order M cap1 c -> er_order M cap2 c ->
  ead_selected M root cap1 tab1 cap2 tab2 c x -> er_order M x c.
Proof.
  intros H1 H2 [[H _]|[[H _]|[_ E]]].
  - exact (ean_order_transitive M classic HM x cap1 c H H1).
  - exact (ean_order_transitive M classic HM x cap2 c H H2).
  - exact (proj2 (er_order_proper M A x c c c E (er_eq_refl M A c))
      (ean_order_reflexive M classic HM c)).
Qed.

Theorem ead_merge_exists root cap1 tab1 cap2 tab2 c sc :
  er_successor M c sc -> er_order M cap1 c -> er_order M cap2 c ->
  exists row, enc_exp_fits M row sc /\ forall x,
    (eaa_member M x row <-> ead_selected M root cap1 tab1 cap2 tab2 c x).
Proof.
  intros Hsc H1 H2.
  destruct (ecs_boolean_row_exists M classic HM (ead_merge_template root)
    (enc_values M [cap1;tab1;cap2;tab2;c]) sc (ead_merge_delta0 root)) as [row [Hfit Hrow]].
  exists row. split; [exact Hfit|]. intro x. rewrite Hrow, ead_merge_denote.
  split; [tauto|]. intro H. split; [|exact H]. intro Hsx.
  apply (ean_successor_strict M classic HM c sc Hsc).
  exact (ean_order_transitive M classic HM sc x c Hsx
    (ead_selected_bound root cap1 tab1 cap2 tab2 c x H1 H2 H)).
Qed.

Lemma ead_merge_subtables root cap1 tab1 cap2 tab2 c row :
  (forall x, eaa_member M x row <-> ead_selected M root cap1 tab1 cap2 tab2 c x) ->
  ead_subtable M cap1 tab1 row /\ ead_subtable M cap2 tab2 row.
Proof.
  intro H. split; intros x Hx Hbit; apply (proj2 (H x)); unfold ead_selected; tauto.
Qed.

End Rows.
Print Assumptions ead_merge_exists.
