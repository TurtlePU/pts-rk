(** Native constructor views with independently usable typed children. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingSyntax EANativeEvalTactics EAAckermannBits
  EAProofSyntaxHConstructors EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyped
  EAProofNativeDiagramClosure EAProofNativeSyntaxTyping.
Unset Implicit Arguments.

Definition eas_typed_unary M term_child p c := exists a,
  ~er_order M c a /\ eas_h_typed M term_child a /\ eas_unary_graph M p a c.
Definition eas_typed_binary M term_child p c := exists a b,
  ~er_order M c a /\ ~er_order M c b /\
  eas_h_typed M term_child a /\ eas_h_typed M term_child b /\ eas_binary_graph M p a b c.

Section Views.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eas_h_closed_restrict cap c T F : eas_h_closed M cap T F -> er_order M c cap ->
  eas_h_closed M c T F.
Proof.
  intros HC Hc. constructor; intros x Hx Hbit.
  - apply (eas_h_terms_closed M cap T F HC x); [|exact Hbit].
    exact (ean_order_transitive M classic HM x c cap Hx Hc).
  - apply (eas_h_formulas_closed M cap T F HC x); [|exact Hbit].
    exact (ean_order_transitive M classic HM x c cap Hx Hc).
Qed.

Theorem eas_selected_typed cap T F (term_root : bool) c : eas_h_closed M cap T F ->
  er_order M c cap -> eaa_member M c (if term_root then T else F) -> eas_h_typed M term_root c.
Proof.
  intros HC Hc Hbit. unfold eas_h_typed.
  apply (eas_h_graph_from_diagram M classic HM (enc_values M (c::nil)) term_root (Var 0) c T F
    ltac:(enc_eval A) (eas_h_closed_restrict cap c T F HC Hc) Hbit).
Qed.

Lemma eas_unary_step_typed cap T F (term_root : bool) p c : eas_h_closed M cap T F -> er_order M c cap ->
  eas_h_unary_step M p (if term_root then T else F) c -> eas_typed_unary M term_root p c.
Proof.
  intros HC Hc [a [Ha [Hbit Hg]]]. exists a. split; [exact Ha|]. split; [|exact Hg].
  apply (eas_selected_typed cap T F term_root a HC); [|exact Hbit].
  apply (ean_order_transitive M classic HM a c cap); [|exact Hc].
  destruct (ean_order_total M classic HM a c); tauto.
Qed.
Lemma eas_binary_step_typed cap T F (term_root : bool) p c : eas_h_closed M cap T F -> er_order M c cap ->
  eas_h_binary_step M p (if term_root then T else F) c -> eas_typed_binary M term_root p c.
Proof.
  intros HC Hc [a [b [Ha [Hb [Hba [Hbb Hg]]]]]]. exists a,b.
  split; [exact Ha|]. split; [exact Hb|]. split.
  - apply (eas_selected_typed cap T F term_root a HC); [|exact Hba].
    apply (ean_order_transitive M classic HM a c cap); [|exact Hc].
    destruct (ean_order_total M classic HM a c); tauto.
  - split; [|exact Hg]. apply (eas_selected_typed cap T F term_root b HC); [|exact Hbb].
    apply (ean_order_transitive M classic HM b c cap); [|exact Hc].
    destruct (ean_order_total M classic HM b c); tauto.
Qed.

Theorem eas_h_term_view c : eas_h_typed M true c ->
  (exists n, er_order M n c /\ eas_var_graph M n c) \/ eas_typed_unary M true eap_vh_pattern c.
Proof.
  intro H. destruct (eas_h_typed_diagram M classic HM true c H) as [T [F [HC Hbit]]].
  destruct (eas_h_terms_closed M c T F HC c (ean_order_reflexive M classic HM c) Hbit) as [Hvar|Hvh].
  - now left.
  - right. exact (eas_unary_step_typed c T F true eap_vh_pattern c HC
      (ean_order_reflexive M classic HM c) Hvh).
Qed.
Theorem eas_h_formula_view c : eas_h_typed M false c ->
  eas_typed_binary M true eap_eq_pattern c \/ eas_typed_binary M true eap_mem_pattern c \/
  eas_typed_binary M false eap_imp_pattern c \/ eas_typed_unary M false eap_not_pattern c \/
  eas_typed_unary M false eap_all_pattern c.
Proof.
  intro H. destruct (eas_h_typed_diagram M classic HM false c H) as [T [F [HC Hbit]]]. clear H.
  destruct (eas_h_formulas_closed M c T F HC c (ean_order_reflexive M classic HM c) Hbit)
    as [H|[H|[H|[H|H]]]].
  - left. exact (eas_binary_step_typed c T F true eap_eq_pattern c HC
      (ean_order_reflexive M classic HM c) H).
  - right; left. exact (eas_binary_step_typed c T F true eap_mem_pattern c HC
      (ean_order_reflexive M classic HM c) H).
  - right; right; left. exact (eas_binary_step_typed c T F false eap_imp_pattern c HC
      (ean_order_reflexive M classic HM c) H).
  - right; right; right; left. exact (eas_unary_step_typed c T F false eap_not_pattern c HC
      (ean_order_reflexive M classic HM c) H).
  - right; right; right; right. exact (eas_unary_step_typed c T F false eap_all_pattern c HC
      (ean_order_reflexive M classic HM c) H).
Qed.

End Views.
Print Assumptions eas_selected_typed.
Print Assumptions eas_h_term_view.
Print Assumptions eas_h_formula_view.
