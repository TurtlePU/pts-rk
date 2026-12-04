(** Native syntax-diagram closure under bounded unions and root insertion. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeCodingSyntax
  EANativeEvalTactics EAAckermannSyntax EAAckermannBits EAProofSyntaxH
  EAProofNativeSyntaxTyped EAProofNativeDiagramRows.
Import ListNotations.
Unset Implicit Arguments.

Definition ead_root_step M (term_root : bool) terms formulas c :=
  if term_root then eas_h_term_step M terms c else eas_h_formula_step M terms formulas c.

Section Closure.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ead_child_subtable cap x a old new : er_order M x cap -> ~er_order M x a ->
  ead_subtable M cap old new -> eaa_member M a old -> eaa_member M a new.
Proof.
  intros Hx Hxa Hsub Hbit. apply Hsub; [|exact Hbit].
  apply (ean_order_transitive M classic HM a x cap); [|exact Hx].
  destruct (ean_order_total M classic HM a x); tauto.
Qed.
Lemma ead_unary_step_mono cap p old new x : er_order M x cap ->
  ead_subtable M cap old new -> eas_h_unary_step M p old x -> eas_h_unary_step M p new x.
Proof.
  intros Hx Hsub [a [Ha [Hbit Hgraph]]]. exists a. split; [exact Ha|]. split; [|exact Hgraph].
  exact (ead_child_subtable cap x a old new Hx Ha Hsub Hbit).
Qed.
Lemma ead_binary_step_mono cap p old new x : er_order M x cap ->
  ead_subtable M cap old new -> eas_h_binary_step M p old x -> eas_h_binary_step M p new x.
Proof.
  intros Hx Hsub [a [b [Ha [Hb [Hba [Hbb Hgraph]]]]]]. exists a,b.
  split; [exact Ha|]. split; [exact Hb|]. split.
  - exact (ead_child_subtable cap x a old new Hx Ha Hsub Hba).
  - split; [|exact Hgraph]. exact (ead_child_subtable cap x b old new Hx Hb Hsub Hbb).
Qed.
Lemma ead_term_step_mono cap old new x : er_order M x cap ->
  ead_subtable M cap old new -> eas_h_term_step M old x -> eas_h_term_step M new x.
Proof.
  intros Hx Hsub [H|H]; [now left|right]. eapply ead_unary_step_mono; eassumption.
Qed.
Lemma ead_formula_step_mono cap T F T' F' x : er_order M x cap ->
  ead_subtable M cap T T' -> ead_subtable M cap F F' ->
  eas_h_formula_step M T F x -> eas_h_formula_step M T' F' x.
Proof.
  intros Hx HT HF [H|[H|[H|[H|H]]]].
  - left. eapply ead_binary_step_mono; eassumption.
  - right; left. eapply ead_binary_step_mono; eassumption.
  - right; right; left. eapply ead_binary_step_mono; eassumption.
  - right; right; right; left. eapply ead_unary_step_mono; eassumption.
  - right; right; right; right. eapply ead_unary_step_mono; eassumption.
Qed.

Lemma ead_term_step_proper terms x y : er_equality M x y ->
  (eas_h_term_step M terms x <-> eas_h_term_step M terms y).
Proof.
  intro E. pose (rho := enc_values M [terms;x]).
  assert (Hy : er_term_denote M rho (Var 1) y).
  { apply (proj1 (er_term_output_proper M A rho (Var 1) x y E)). enc_eval A. }
  rewrite <- (eas_h_term_step_denote M classic HM rho (Var 0) (Var 1) terms x
    ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (eas_h_term_step_denote M classic HM rho (Var 0) (Var 1) terms y ltac:(enc_eval A) Hy).
  reflexivity.
Qed.
Lemma ead_formula_step_proper terms formulas x y : er_equality M x y ->
  (eas_h_formula_step M terms formulas x <-> eas_h_formula_step M terms formulas y).
Proof.
  intro E. pose (rho := enc_values M [terms;formulas;x]).
  assert (Hy : er_term_denote M rho (Var 2) y).
  { apply (proj1 (er_term_output_proper M A rho (Var 2) x y E)). enc_eval A. }
  rewrite <- (eas_h_formula_step_denote M classic HM rho (Var 0) (Var 1) (Var 2) terms formulas x
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (eas_h_formula_step_denote M classic HM rho (Var 0) (Var 1) (Var 2) terms formulas y
      ltac:(enc_eval A) ltac:(enc_eval A) Hy). reflexivity.
Qed.

Lemma ead_merge_closed term_root cap1 T1 F1 cap2 T2 F2 c T F :
  eas_h_closed M cap1 T1 F1 -> eas_h_closed M cap2 T2 F2 ->
  (forall x, eaa_member M x T <-> ead_selected M term_root cap1 T1 cap2 T2 c x) ->
  (forall x, eaa_member M x F <-> ead_selected M (negb term_root) cap1 F1 cap2 F2 c x) ->
  ead_root_step M term_root T F c -> eas_h_closed M c T F.
Proof.
  intros HC1 HC2 HT HF Hroot.
  destruct (ead_merge_subtables M term_root cap1 T1 cap2 T2 c T HT) as [HT1 HT2].
  destruct (ead_merge_subtables M (negb term_root) cap1 F1 cap2 F2 c F HF) as [HF1 HF2].
  constructor; intros x Hxc Hbit.
  - apply HT in Hbit. destruct Hbit as [[Hcap Hbit]|[[Hcap Hbit]|[Hflag E]]].
    + exact (ead_term_step_mono cap1 T1 T x Hcap HT1 (eas_h_terms_closed M cap1 T1 F1 HC1 x Hcap Hbit)).
    + exact (ead_term_step_mono cap2 T2 T x Hcap HT2 (eas_h_terms_closed M cap2 T2 F2 HC2 x Hcap Hbit)).
    + destruct term_root; [|discriminate]. apply (proj2 (ead_term_step_proper T x c E)). exact Hroot.
  - apply HF in Hbit. destruct Hbit as [[Hcap Hbit]|[[Hcap Hbit]|[Hflag E]]].
    + exact (ead_formula_step_mono cap1 T1 F1 T F x Hcap HT1 HF1
        (eas_h_formulas_closed M cap1 T1 F1 HC1 x Hcap Hbit)).
    + exact (ead_formula_step_mono cap2 T2 F2 T F x Hcap HT2 HF2
        (eas_h_formulas_closed M cap2 T2 F2 HC2 x Hcap Hbit)).
    + destruct term_root; [discriminate|]. apply (proj2 (ead_formula_step_proper T F x c E)). exact Hroot.
Qed.

Theorem ead_diagram_construct term_root cap1 T1 F1 cap2 T2 F2 c sc :
  er_successor M c sc -> er_order M cap1 c -> er_order M cap2 c ->
  eas_h_closed M cap1 T1 F1 -> eas_h_closed M cap2 T2 F2 ->
  (forall T F, ead_subtable M cap1 T1 T -> ead_subtable M cap1 F1 F ->
    ead_subtable M cap2 T2 T -> ead_subtable M cap2 F2 F -> ead_root_step M term_root T F c) ->
  exists T F, enc_exp_fits M T sc /\ enc_exp_fits M F sc /\ eas_h_closed M c T F /\
    eaa_member M c (if term_root then T else F).
Proof.
  intros Hsc H1 H2 HC1 HC2 Hstep.
  destruct (ead_merge_exists M classic HM term_root cap1 T1 cap2 T2 c sc Hsc H1 H2) as [T [HTfit HT]].
  destruct (ead_merge_exists M classic HM (negb term_root) cap1 F1 cap2 F2 c sc Hsc H1 H2) as [F [HFfit HF]].
  destruct (ead_merge_subtables M term_root cap1 T1 cap2 T2 c T HT) as [HT1 HT2].
  destruct (ead_merge_subtables M (negb term_root) cap1 F1 cap2 F2 c F HF) as [HF1 HF2].
  exists T,F. split; [exact HTfit|]. split; [exact HFfit|]. split.
  - exact (ead_merge_closed term_root cap1 T1 F1 cap2 T2 F2 c T F HC1 HC2 HT HF
      (Hstep T F HT1 HF1 HT2 HF2)).
  - destruct term_root; [apply (proj2 (HT c))|apply (proj2 (HF c))];
      right; right; split; try reflexivity; apply er_eq_refl; exact A.
Qed.

Theorem ead_graph_of_tables rho (term_root : bool) tc c sc e T F :
  er_term_denote M rho tc c -> er_successor M c sc -> er_exponent M sc e ->
  er_order M T e -> er_order M F e -> eas_h_closed M c T F ->
  eaa_member M c (if term_root then T else F) ->
  er_formula_denote M rho (eap_h_diagram_formula term_root tc).
Proof.
  intros Hc Hsc He HT HF HC Hroot.
  assert (Hcap : er_term_denote M rho (exp2 (succ tc)) e) by (enc_eval A).
  unfold eap_h_diagram_formula. rewrite (enc_bounded_exists_denote M classic A rho (exp2 (succ tc)) _ e Hcap).
  exists T. split; [exact HT|].
  rewrite (enc_bounded_exists_denote M classic A (er_extend M T rho)
    (ren_term S (exp2 (succ tc))) _ e ltac:(enc_eval A)). exists F. split; [exact HF|].
  rewrite !(er_and_denote M classic). split.
  - apply (proj2 (eas_selected_denote M classic HM (er_extend M F (er_extend M T rho))
      (if term_root then Var 1 else Var 0) (ren_term S (ren_term S tc))
      (if term_root then T else F) c ltac:(destruct term_root; enc_eval A) ltac:(enc_eval A))). exact Hroot.
  - split.
    + rewrite (enc_bounded_forall_denote M A (er_extend M F (er_extend M T rho))
        (ren_term S (ren_term S tc)) _ c ltac:(enc_eval A)). intros x Hxc Hbit.
      apply (proj2 (eas_h_term_step_denote M classic HM (er_extend M x (er_extend M F (er_extend M T rho)))
        (Var 2) (Var 0) T x ltac:(enc_eval A) ltac:(enc_eval A))).
      apply (eas_h_terms_closed M c T F HC x Hxc).
      exact (proj1 (eas_selected_denote M classic HM (er_extend M x (er_extend M F (er_extend M T rho)))
        (Var 2) (Var 0) T x ltac:(enc_eval A) ltac:(enc_eval A)) Hbit).
    + rewrite (enc_bounded_forall_denote M A (er_extend M F (er_extend M T rho))
        (ren_term S (ren_term S tc)) _ c ltac:(enc_eval A)). intros x Hxc Hbit.
      apply (proj2 (eas_h_formula_step_denote M classic HM (er_extend M x (er_extend M F (er_extend M T rho)))
        (Var 2) (Var 1) (Var 0) T F x ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))).
      apply (eas_h_formulas_closed M c T F HC x Hxc).
      exact (proj1 (eas_selected_denote M classic HM (er_extend M x (er_extend M F (er_extend M T rho)))
        (Var 1) (Var 0) F x ltac:(enc_eval A) ltac:(enc_eval A)) Hbit).
Qed.

Theorem eas_h_graph_build rho term_root tc c cap1 T1 F1 cap2 T2 F2 :
  er_term_denote M rho tc c -> er_order M cap1 c -> er_order M cap2 c ->
  eas_h_closed M cap1 T1 F1 -> eas_h_closed M cap2 T2 F2 ->
  (forall T F, ead_subtable M cap1 T1 T -> ead_subtable M cap1 F1 F ->
    ead_subtable M cap2 T2 T -> ead_subtable M cap2 F2 F -> ead_root_step M term_root T F c) ->
  er_formula_denote M rho (eap_h_diagram_formula term_root tc).
Proof.
  intros Hc H1 H2 HC1 HC2 Hstep.
  destruct (er_unary_total M A 0 c) as [sc Hsc]. destruct (er_unary_total M A 1 sc) as [e He].
  destruct (ead_diagram_construct term_root cap1 T1 F1 cap2 T2 F2 c sc Hsc H1 H2 HC1 HC2 Hstep)
    as [T [F [HT [HF [HC Hroot]]]]].
  apply (ead_graph_of_tables rho term_root tc c sc e T F Hc Hsc He); try assumption.
  - destruct (ean_order_total M classic HM T e); [assumption|exfalso; exact (HT e He H)].
  - destruct (ean_order_total M classic HM F e); [assumption|exfalso; exact (HF e He H)].
Qed.

Theorem eas_h_graph_from_diagram rho (term_root : bool) tc c T F :
  er_term_denote M rho tc c -> eas_h_closed M c T F ->
  eaa_member M c (if term_root then T else F) ->
  er_formula_denote M rho (eap_h_diagram_formula term_root tc).
Proof.
  intros Hc HC Hroot. apply (eas_h_graph_build rho term_root tc c c T F c T F Hc
    (ean_order_reflexive M classic HM c) (ean_order_reflexive M classic HM c) HC HC).
  intros T' F' HT HF _ _. destruct term_root.
  - apply (ead_term_step_mono c T T' c (ean_order_reflexive M classic HM c) HT).
    exact (eas_h_terms_closed M c T F HC c (ean_order_reflexive M classic HM c) Hroot).
  - apply (ead_formula_step_mono c T F T' F' c (ean_order_reflexive M classic HM c) HT HF).
    exact (eas_h_formulas_closed M c T F HC c (ean_order_reflexive M classic HM c) Hroot).
Qed.

End Closure.
Print Assumptions ead_diagram_construct.
Print Assumptions eas_h_graph_build.
Print Assumptions eas_h_graph_from_diagram.
