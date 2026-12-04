(** Native outer-tag determinacy and unary-constructor injectivity for the
    actual H coding graphs.  No decoded standard syntax is assumed. *)
From Stdlib Require Import Lists.List Setoid Morphisms.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EANativeTermAlgebra EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofNativeSyntaxValues EAProofNativeSyntaxPrefix EAProofNativeSyntaxFork.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint eas_spine_pattern (tags : list code_tree) := match tags with
  | [] => EAPCode 0
  | t::ts => EAPFork (EAPFixed t) (eas_spine_pattern ts) end.
Fixpoint eas_spine_values M rho (tags : list code_tree) input output := match tags with
  | [] => er_equality M output input
  | t::ts => exists middle, eas_prefix M rho (true::tree_bits t) middle output /\
      eas_spine_values M rho ts input middle end.

Section NativeConstructors.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eas_pattern_fork_values rho p q codes naturals out c : er_term_denote M rho out c ->
  (er_formula_denote M rho (eap_pattern_formula (EAPFork p q) codes naturals out) <->
    exists a b, er_order M a c /\ er_order M b c /\ eas_fork_values M a b c /\
      er_formula_denote M (er_extend M b (er_extend M a rho))
        (eap_pattern_formula p (eap_lift_slots codes) (eap_lift_slots naturals) (Var 1)) /\
      er_formula_denote M (er_extend M b (er_extend M a rho))
        (eap_pattern_formula q (eap_lift_slots codes) (eap_lift_slots naturals) (Var 0))).
Proof.
  intro Hc. cbn [eap_pattern_formula].
  rewrite (enc_bounded_exists_denote M classic A rho out _ c Hc). split.
  - intros [a [Ha H]]. rewrite (enc_bounded_exists_denote M classic A (er_extend M a rho)
      (ren_term S out) _ c ltac:(enc_eval A)) in H.
    destruct H as [b [Hb H]]. apply (er_and_denote M classic) in H as [Hfork H].
    apply (er_and_denote M classic) in H as [Hp Hq].
    apply (proj1 (eas_fork_values_denote M classic HM (er_extend M b (er_extend M a rho))
      (Var 1) (Var 0) (ren_term S (ren_term S out)) a b c
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))) in Hfork.
    exists a,b. auto.
  - intros [a [b [Ha [Hb [Hfork [Hp Hq]]]]]]. exists a. split; [exact Ha|].
    rewrite (enc_bounded_exists_denote M classic A (er_extend M a rho)
      (ren_term S out) _ c ltac:(enc_eval A)). exists b. split; [exact Hb|].
    apply (er_and_denote M classic). split.
    + apply (proj2 (eas_fork_values_denote M classic HM (er_extend M b (er_extend M a rho))
        (Var 1) (Var 0) (ren_term S (ren_term S out)) a b c
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), Hfork.
    + apply (er_and_denote M classic). auto.
Qed.

Theorem eas_pattern_fixed_head rho tree p codes naturals out c : er_term_denote M rho out c ->
  er_formula_denote M rho (eap_pattern_formula (EAPFork (EAPFixed tree) p) codes naturals out) ->
  exists suffix, eas_prefix M rho (true::tree_bits tree) suffix c.
Proof.
  intros Hc H. apply (eas_pattern_fork_values rho (EAPFixed tree) p codes naturals out c Hc) in H
    as (a & b & Ha & Hb & Hfork & Hfixed & Hbody).
  cbn [eap_pattern_formula] in Hfixed.
  apply (proj1 (enc_eq_value M A (er_extend M b (er_extend M a rho)) (Var 1)
    (eap_literal (word_code (tree_bits tree))) a ltac:(enc_eval A))) in Hfixed.
  apply (proj1 (eas_literal_valuation M (er_extend M b (er_extend M a rho)) rho _ a)) in Hfixed.
  exists b. apply (proj1 (eas_fork_values_fixed_prefix M classic HM rho (tree_bits tree) a b c Hfixed)), Hfork.
Qed.

Theorem eas_pattern_head_unique rho tree tree' p q codes naturals codes' naturals' out :
  er_formula_denote M rho (eap_pattern_formula (EAPFork (EAPFixed tree) p) codes naturals out) ->
  er_formula_denote M rho (eap_pattern_formula (EAPFork (EAPFixed tree') q) codes' naturals' out) -> tree=tree'.
Proof.
  intros H H'. destruct (er_term_total M A rho out) as [c Hc].
  destruct (eas_pattern_fixed_head rho tree p codes naturals out c Hc H) as [b Hb],
    (eas_pattern_fixed_head rho tree' q codes' naturals' out c Hc H') as [b' Hb'].
  exact (proj1 (eas_fixed_fork_prefix_unique M classic HM rho tree tree' b b' c Hb Hb')).
Qed.

Lemma eas_spine_valuation rho tau tags input output :
  eas_spine_values M rho tags input output <-> eas_spine_values M tau tags input output.
Proof.
  revert input output. induction tags; intros input output; cbn [eas_spine_values]; [reflexivity|].
  setoid_rewrite (eas_prefix_valuation M rho tau). setoid_rewrite IHtags. reflexivity.
Qed.

Theorem eas_spine_denote rho tags input output a c : er_term_denote M rho input a -> er_term_denote M rho output c ->
  (er_formula_denote M rho (eap_unary_formula (eas_spine_pattern tags) input output) <->
    eas_spine_values M rho tags a c).
Proof.
  revert rho input output a c. induction tags as [|tree tags IH]; intros rho input output a c Ha Hc.
  - apply er_eq_values; assumption.
  - change (er_formula_denote M rho (eap_pattern_formula
      (EAPFork (EAPFixed tree) (eas_spine_pattern tags)) (fun _ => input) (fun _ => zero) output) <->
      exists middle, eas_prefix M rho (true::tree_bits tree) middle c /\ eas_spine_values M rho tags a middle).
    rewrite (eas_pattern_fork_values rho (EAPFixed tree) (eas_spine_pattern tags)
      (fun _ => input) (fun _ => zero) output c Hc). split.
    + intros (p & b & Hp & Hb & Hfork & Hfixed & Hbody).
      cbn [eap_pattern_formula] in Hfixed.
      apply (proj1 (enc_eq_value M A (er_extend M b (er_extend M p rho)) (Var 1)
        (eap_literal (word_code (tree_bits tree))) p ltac:(enc_eval A))) in Hfixed.
      apply (proj1 (eas_literal_valuation M (er_extend M b (er_extend M p rho)) rho _ p)) in Hfixed.
      exists b. split.
      * apply (proj1 (eas_fork_values_fixed_prefix M classic HM rho (tree_bits tree) p b c Hfixed)), Hfork.
      * apply (proj1 (eas_spine_valuation (er_extend M b (er_extend M p rho)) rho tags a b)).
        apply (proj1 (IH (er_extend M b (er_extend M p rho)) (ren_term S (ren_term S input))
          (Var 0) a b ltac:(enc_eval A) ltac:(enc_eval A))). exact Hbody.
    + intros [b [Hprefix Hbody]].
      destruct (er_term_total M A rho (eap_literal (word_code (tree_bits tree)))) as [p Hp].
      pose proof (proj2 (eas_fork_values_fixed_prefix M classic HM rho (tree_bits tree) p b c Hp) Hprefix) as Hfork.
      destruct (eas_fork_values_bounds M classic HM p b c Hfork) as [Hpc Hbc].
      exists p,b. split; [exact Hpc|]. split; [exact Hbc|]. split; [exact Hfork|]. split.
      * cbn [eap_pattern_formula]. apply (proj2 (enc_eq_value M A (er_extend M b (er_extend M p rho))
          (Var 1) (eap_literal (word_code (tree_bits tree))) p ltac:(enc_eval A))).
        apply (proj2 (eas_literal_valuation M (er_extend M b (er_extend M p rho)) rho _ p)), Hp.
      * apply (proj2 (IH (er_extend M b (er_extend M p rho)) (ren_term S (ren_term S input))
          (Var 0) a b ltac:(enc_eval A) ltac:(enc_eval A))).
        apply (proj2 (eas_spine_valuation (er_extend M b (er_extend M p rho)) rho tags a b)), Hbody.
Qed.

Theorem eas_spine_unique rho tags a b c d : er_equality M c d ->
  eas_spine_values M rho tags a c -> eas_spine_values M rho tags b d -> er_equality M a b.
Proof.
  revert a b c d. induction tags as [|tree tags IH]; intros a b c d E H H'; cbn [eas_spine_values] in *.
  - exact (er_eq_trans M A a c b (er_eq_sym M A c a H) (er_eq_trans M A c d b E H')).
  - destruct H as [x [Hx H]], H' as [y [Hy H']].
    apply (proj2 (eas_prefix_proper M classic HM rho (true::tree_bits tree) y c y d
      (er_eq_refl M A y) E)) in Hy.
    exact (IH a b x y (eas_prefix_cancel M classic HM rho (true::tree_bits tree) x y c Hx Hy) H H').
Qed.

Theorem eas_spine_injective rho tags a b c :
  er_formula_denote M rho (eap_unary_formula (eas_spine_pattern tags) a c) ->
  er_formula_denote M rho (eap_unary_formula (eas_spine_pattern tags) b c) -> ent_equal M A rho a b.
Proof.
  intros H H'. destruct (er_term_total M A rho a) as [av Ha],
    (er_term_total M A rho b) as [bv Hb], (er_term_total M A rho c) as [cv Hc].
  apply (proj1 (eas_spine_denote rho tags a c av cv Ha Hc)) in H.
  apply (proj1 (eas_spine_denote rho tags b c bv cv Hb Hc)) in H'.
  apply (proj2 (er_eq_values M A rho a b av bv Ha Hb)).
  exact (eas_spine_unique rho tags av bv cv cv (er_eq_refl M A cv) H H').
Qed.

Theorem eas_h_vh_injective rho a b c : er_formula_denote M rho (eap_h_vh_formula a c) ->
  er_formula_denote M rho (eap_h_vh_formula b c) -> ent_equal M A rho a b.
Proof. exact (eas_spine_injective rho [Atom 2;Atom 0] a b c). Qed.
Theorem eas_h_not_injective rho a b c : er_formula_denote M rho (eap_h_not_formula a c) ->
  er_formula_denote M rho (eap_h_not_formula b c) -> ent_equal M A rho a b.
Proof. exact (eas_spine_injective rho [Atom 5] a b c). Qed.
Theorem eas_h_all_injective rho a b c : er_formula_denote M rho (eap_h_all_formula a c) ->
  er_formula_denote M rho (eap_h_all_formula b c) -> ent_equal M A rho a b.
Proof. exact (eas_spine_injective rho [Atom 6] a b c). Qed.

End NativeConstructors.
Print Assumptions eas_pattern_head_unique.
Print Assumptions eas_spine_denote.
Print Assumptions eas_h_vh_injective.
Print Assumptions eas_h_not_injective.
Print Assumptions eas_h_all_injective.
