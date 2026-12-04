(** Native closure-table meaning of the unchanged H grammar graph.  The
    tables and codes range over arbitrary original EA model values. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeCodingSyntax
  EANativeEvalTactics EAAckermannSyntax EAAckermannBits
  EAProofSyntaxTable EAProofSyntaxH EAProofSyntaxHConstructors
  EAProofNativeSyntaxPatterns.
Import ListNotations.
Unset Implicit Arguments.

Definition eas_h_unary_step M p table c := exists a,
  ~er_order M c a /\ eaa_member M a table /\ eas_unary_graph M p a c.
Definition eas_h_binary_step M p table c := exists a b,
  ~er_order M c a /\ ~er_order M c b /\ eaa_member M a table /\ eaa_member M b table /\
  eas_binary_graph M p a b c.
Definition eas_h_term_step M table c :=
  (exists n, er_order M n c /\ eas_var_graph M n c) \/ eas_h_unary_step M eap_vh_pattern table c.
Definition eas_h_formula_step M terms formulas c :=
  eas_h_binary_step M eap_eq_pattern terms c \/ eas_h_binary_step M eap_mem_pattern terms c \/
  eas_h_binary_step M eap_imp_pattern formulas c \/ eas_h_unary_step M eap_not_pattern formulas c \/
  eas_h_unary_step M eap_all_pattern formulas c.
Record eas_h_closed M cap terms formulas : Prop := {
  eas_h_terms_closed : forall x, er_order M x cap -> eaa_member M x terms -> eas_h_term_step M terms x;
  eas_h_formulas_closed : forall x, er_order M x cap -> eaa_member M x formulas -> eas_h_formula_step M terms formulas x
}.

Section NativeTypedSyntax.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eas_selected_denote rho tt ti table i : er_term_denote M rho tt table -> er_term_denote M rho ti i ->
  (er_formula_denote M rho (eap_selected_formula tt ti) <-> eaa_member M i table).
Proof. intros Ht Hi. exact (eaa_member_denote M classic HM rho ti tt i table Hi Ht). Qed.
Lemma eas_h_child_values rho tt ta tc table a c : er_term_denote M rho tt table ->
  er_term_denote M rho ta a -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_h_child_formula tt ta tc) <-> ~er_order M c a /\ eaa_member M a table).
Proof.
  intros Ht Ha Hc. unfold eap_h_child_formula. rewrite (er_and_denote M classic).
  change ((~er_formula_denote M rho (le tc ta)) /\ er_formula_denote M rho (eap_selected_formula tt ta) <->
    ~er_order M c a /\ eaa_member M a table).
  rewrite (er_le_values M A rho tc ta c a Hc Ha), (eas_selected_denote rho tt ta table a Ht Ha). reflexivity.
Qed.

Lemma eas_h_unary_step_denote rho p tt tc table c : er_term_denote M rho tt table -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_h_unary_case p tt tc) <-> eas_h_unary_step M p table c).
Proof.
  intros Ht Hc. unfold eap_h_unary_case. rewrite (enc_bounded_exists_denote M classic A rho tc _ c Hc).
  assert (E : forall a, er_formula_denote M (er_extend M a rho)
    (And (eap_h_child_formula (ren_term S tt) (Var 0) (ren_term S tc))
      (eap_unary_formula p (Var 0) (ren_term S tc))) <->
    ~er_order M c a /\ eaa_member M a table /\ eas_unary_graph M p a c).
  { intro a. rewrite (er_and_denote M classic),
      (eas_h_child_values (er_extend M a rho) (ren_term S tt) (Var 0) (ren_term S tc) table a c
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (eas_unary_graph_denote M classic HM (er_extend M a rho) p (Var 0) (ren_term S tc) a c
        ltac:(enc_eval A) ltac:(enc_eval A)). tauto. }
  setoid_rewrite E. unfold eas_h_unary_step. split.
  - intros [a [_ H]]. now exists a.
  - intros [a [Hca H]]. exists a. split; [destruct (ean_order_total M classic HM a c); tauto|auto].
Qed.

Lemma eas_h_binary_step_denote rho p tt tc table c : er_term_denote M rho tt table -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_h_binary_case p tt tc) <-> eas_h_binary_step M p table c).
Proof.
  intros Ht Hc. unfold eap_h_binary_case. rewrite (enc_bounded_exists_denote M classic A rho tc _ c Hc).
  assert (E : forall a, er_formula_denote M (er_extend M a rho)
    (bounded_exists (ren_term S tc)
      (And (eap_h_child_formula (ren_term S (ren_term S tt)) (Var 1) (ren_term S (ren_term S tc)))
        (And (eap_h_child_formula (ren_term S (ren_term S tt)) (Var 0) (ren_term S (ren_term S tc)))
          (eap_binary_formula p (Var 1) (Var 0) (ren_term S (ren_term S tc)))))) <->
    exists b, er_order M b c /\ ~er_order M c a /\ ~er_order M c b /\
      eaa_member M a table /\ eaa_member M b table /\ eas_binary_graph M p a b c).
  { intro a. rewrite (enc_bounded_exists_denote M classic A (er_extend M a rho) (ren_term S tc) _ c ltac:(enc_eval A)).
    assert (F : forall b, er_formula_denote M (er_extend M b (er_extend M a rho))
      (And (eap_h_child_formula (ren_term S (ren_term S tt)) (Var 1) (ren_term S (ren_term S tc)))
        (And (eap_h_child_formula (ren_term S (ren_term S tt)) (Var 0) (ren_term S (ren_term S tc)))
          (eap_binary_formula p (Var 1) (Var 0) (ren_term S (ren_term S tc))))) <->
      ~er_order M c a /\ ~er_order M c b /\ eaa_member M a table /\ eaa_member M b table /\
        eas_binary_graph M p a b c).
    { intro b. rewrite !(er_and_denote M classic),
        (eas_h_child_values (er_extend M b (er_extend M a rho)) (ren_term S (ren_term S tt)) (Var 1)
          (ren_term S (ren_term S tc)) table a c ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
        (eas_h_child_values (er_extend M b (er_extend M a rho)) (ren_term S (ren_term S tt)) (Var 0)
          (ren_term S (ren_term S tc)) table b c ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
        (eas_binary_graph_denote M classic HM (er_extend M b (er_extend M a rho)) p (Var 1) (Var 0)
          (ren_term S (ren_term S tc)) a b c ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). tauto. }
    setoid_rewrite F. reflexivity. }
  setoid_rewrite E. unfold eas_h_binary_step. split.
  - intros [a [_ [b [_ H]]]]. exists a,b. exact H.
  - intros [a [b [Hca [Hcb H]]]]. exists a. split; [destruct (ean_order_total M classic HM a c); tauto|].
    exists b. split; [destruct (ean_order_total M classic HM b c); tauto|auto].
Qed.

Theorem eas_h_term_step_denote rho tt tc table c : er_term_denote M rho tt table -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_h_term_step_formula tt tc) <-> eas_h_term_step M table c).
Proof.
  intros Ht Hc. unfold eap_h_term_step_formula. rewrite (er_or_denote M classic),
    (enc_bounded_exists_denote M classic A rho tc _ c Hc).
  assert (E : forall n, er_formula_denote M (er_extend M n rho) (eap_h_var_formula (Var 0) (ren_term S tc)) <->
    eas_var_graph M n c).
  { intro n. apply eas_var_graph_denote; assumption || (enc_eval A). }
  setoid_rewrite E. rewrite (eas_h_unary_step_denote rho eap_vh_pattern tt tc table c Ht Hc). reflexivity.
Qed.
Theorem eas_h_formula_step_denote rho tt tf tc terms formulas c :
  er_term_denote M rho tt terms -> er_term_denote M rho tf formulas -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_h_formula_step_formula tt tf tc) <-> eas_h_formula_step M terms formulas c).
Proof.
  intros Ht Hf Hc. unfold eap_h_formula_step_formula. rewrite (er_or_denote M classic),
    (eas_h_binary_step_denote rho eap_eq_pattern tt tc terms c Ht Hc), (er_or_denote M classic),
    (eas_h_binary_step_denote rho eap_mem_pattern tt tc terms c Ht Hc), (er_or_denote M classic),
    (eas_h_binary_step_denote rho eap_imp_pattern tf tc formulas c Hf Hc), (er_or_denote M classic),
    (eas_h_unary_step_denote rho eap_not_pattern tf tc formulas c Hf Hc),
    (eas_h_unary_step_denote rho eap_all_pattern tf tc formulas c Hf Hc). reflexivity.
Qed.

Theorem eas_h_graph_has_diagram rho term_root tc c : er_term_denote M rho tc c ->
  er_formula_denote M rho (eap_h_diagram_formula term_root tc) ->
  exists terms formulas, eas_h_closed M c terms formulas /\
    eaa_member M c (if term_root then terms else formulas).
Proof.
  intros Hc H. destruct (er_term_total M A rho (exp2 (succ tc))) as [cap Hcap].
  unfold eap_h_diagram_formula in H.
  rewrite (enc_bounded_exists_denote M classic A rho (exp2 (succ tc)) _ cap Hcap) in H.
  destruct H as [terms [_ H]].
  rewrite (enc_bounded_exists_denote M classic A (er_extend M terms rho)
    (ren_term S (exp2 (succ tc))) _ cap ltac:(enc_eval A)) in H.
  destruct H as [formulas [_ H]]. rewrite !(er_and_denote M classic) in H.
  destruct H as [Hroot [HT HF]].
  apply (proj1 (eas_selected_denote (er_extend M formulas (er_extend M terms rho))
    (if term_root then Var 1 else Var 0) (ren_term S (ren_term S tc))
    (if term_root then terms else formulas) c ltac:(destruct term_root; enc_eval A) ltac:(enc_eval A))) in Hroot.
  exists terms,formulas. split; [|exact Hroot]. constructor.
  - intros x Hxc Hsel. rewrite (enc_bounded_forall_denote M A
      (er_extend M formulas (er_extend M terms rho)) (ren_term S (ren_term S tc)) _ c ltac:(enc_eval A)) in HT.
    specialize (HT x Hxc). apply (proj1 (eas_h_term_step_denote
      (er_extend M x (er_extend M formulas (er_extend M terms rho))) (Var 2) (Var 0) terms x
      ltac:(enc_eval A) ltac:(enc_eval A))). apply HT.
    apply (proj2 (eas_selected_denote (er_extend M x (er_extend M formulas (er_extend M terms rho)))
      (Var 2) (Var 0) terms x ltac:(enc_eval A) ltac:(enc_eval A))), Hsel.
  - intros x Hxc Hsel. rewrite (enc_bounded_forall_denote M A
      (er_extend M formulas (er_extend M terms rho)) (ren_term S (ren_term S tc)) _ c ltac:(enc_eval A)) in HF.
    specialize (HF x Hxc). apply (proj1 (eas_h_formula_step_denote
      (er_extend M x (er_extend M formulas (er_extend M terms rho))) (Var 2) (Var 1) (Var 0) terms formulas x
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))). apply HF.
    apply (proj2 (eas_selected_denote (er_extend M x (er_extend M formulas (er_extend M terms rho)))
      (Var 1) (Var 0) formulas x ltac:(enc_eval A) ltac:(enc_eval A))), Hsel.
Qed.

End NativeTypedSyntax.
Print Assumptions eas_h_term_step_denote.
Print Assumptions eas_h_formula_step_denote.
Print Assumptions eas_h_graph_has_diagram.
