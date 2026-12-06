(** Exact semantics of the bounded H-to-EA interpretation.  The proof works
    with relational values modulo model equality and selects no representatives. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax
  EANativeEvalTactics EANativeOrder EAAckermannSyntax EAAckermannBits EAAckermannVBarSemantics
  EAAckermannModelCarrier EAAckermannInterpretationSyntax.
Unset Implicit Arguments.

Lemma eai_exists_denote M (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    rho t p d : er_term_denote M rho t d ->
  (er_formula_denote M rho (eai_exists t p) <->
    exists x, ~ er_order M d x /\ er_formula_denote M (er_extend M x rho) p).
Proof.
  intro Hd. pose (A := er_model_algebra M HM). unfold eai_exists.
  rewrite (enc_bounded_exists_denote M classic A rho t _ d Hd).
  assert (E : forall x, er_formula_denote M (er_extend M x rho)
      (And (Not (le (ren_term S t) (Var 0))) p) <->
      ~ er_order M d x /\ er_formula_denote M (er_extend M x rho) p).
  { intro x. rewrite (er_and_denote M classic).
    change ((~er_formula_denote M (er_extend M x rho) (le (ren_term S t) (Var 0))) /\
      er_formula_denote M (er_extend M x rho) p <->
      ~ er_order M d x /\ er_formula_denote M (er_extend M x rho) p).
    rewrite (er_le_values M A (er_extend M x rho) (ren_term S t) (Var 0) d x
      ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. split.
  - intros [x [_ [Hx Hp]]]. exists x. auto.
  - intros [x [Hx Hp]]. exists x. split; [|auto].
    destruct (ean_order_total M classic HM x d); [assumption|contradiction].
Qed.

Lemma eai_forall_denote M (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    rho t p d : er_term_denote M rho t d ->
  (er_formula_denote M rho (eai_forall t p) <->
    forall x, ~ er_order M d x -> er_formula_denote M (er_extend M x rho) p).
Proof.
  intro Hd. pose (A := er_model_algebra M HM). unfold eai_forall.
  rewrite (enc_bounded_forall_denote M A rho t _ d Hd).
  assert (E : forall x, er_formula_denote M (er_extend M x rho)
      (Imp (Not (le (ren_term S t) (Var 0))) p) <->
      (~ er_order M d x -> er_formula_denote M (er_extend M x rho) p)).
  { intro x. change ((~er_formula_denote M (er_extend M x rho)
      (le (ren_term S t) (Var 0)) -> er_formula_denote M (er_extend M x rho) p) <->
      (~ er_order M d x -> er_formula_denote M (er_extend M x rho) p)).
    rewrite (er_le_values M A (er_extend M x rho) (ren_term S t) (Var 0) d x
      ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. split.
  - intros H x Hx. apply H; [|exact Hx].
    destruct (ean_order_total M classic HM x d); [assumption|contradiction].
  - intros H x _ Hx. now apply H.
Qed.

Section Interpretation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M) (c w n B D : er_carrier M) (z : eah_carrier M D).
Let A := er_model_algebra M HM.
Let H := eah_structure M c w n B D z.

Lemma eai_lift_evaluations rho tau sigma x :
  (forall i, er_term_denote M rho (sigma i) (eah_value M D (tau i))) ->
  forall i, er_term_denote M (er_extend M x rho) (eai_lift sigma i) (eah_value M D (tau i)).
Proof. intros Hs i. unfold eai_lift. pose proof (Hs i). enc_eval A. Qed.

Lemma eai_under_evaluations rho tau sigma (x : eah_carrier M D) :
  (forall i, er_term_denote M rho (sigma i) (eah_value M D (tau i))) ->
  forall i, er_term_denote M (er_extend M (eah_value M D x) rho) (up_subst sigma i)
    (eah_value M D (er_extend H x tau i)).
Proof.
  intros Hs [|i]; cbn [up_subst er_extend].
  - apply er_var_eval, A.
  - pose proof (Hs i). enc_eval A.
Qed.

Theorem eai_term_graph_denote t : term_wf TH t = true ->
  forall tc tw tn tB tD sigma out rho tau (y : eah_carrier M D),
  er_term_denote M rho tc c -> er_term_denote M rho tw w -> er_term_denote M rho tn n ->
  er_term_denote M rho tB B -> er_term_denote M rho tD D ->
  (forall i, er_term_denote M rho (sigma i) (eah_value M D (tau i))) ->
  er_term_denote M rho out (eah_value M D y) ->
  (er_formula_denote M rho (eai_term_graph tc tw tn tB tD sigma t out) <->
    er_term_denote H tau t y).
Proof.
  induction t; intros Wt tc tw tn tB tD sigma out rho tau y Hc Hw Hn HB HD Hs Ho.
  - cbn [eai_term_graph]. exact (er_eq_values M A rho (sigma n0) out
      (eah_value M D (tau n0)) (eah_value M D y) (Hs n0) Ho).
  - discriminate.
  - destruct n0; [|discriminate]. cbn [term_wf fn1_ok] in Wt.
    cbn [eai_term_graph]. rewrite (eai_exists_denote M classic HM rho tD _ D HD).
    split.
    + intros [x [Hx Hp]]. apply (er_and_denote M classic) in Hp as [Ht Hv].
      pose (X := (exist _ x Hx : eah_carrier M D)). exists X. split.
      * apply (proj1 (IHt Wt (ren_term S tc) (ren_term S tw) (ren_term S tn)
          (ren_term S tB) (ren_term S tD) (eai_lift sigma) (Var 0)
          (er_extend M x rho) tau X ltac:(enc_eval A) ltac:(enc_eval A)
          ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
          (eai_lift_evaluations rho tau sigma x Hs) ltac:(enc_eval A))). exact Ht.
      * exact (proj1 (eav_graph_denote M classic HM (er_extend M x rho)
          (ren_term S tc) (ren_term S tw) (ren_term S tn) (ren_term S tB)
          (Var 0) (ren_term S out) c w n B x (eah_value M D y)
          ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
          ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)) Hv).
    + intros [X [Ht Hv]]. exists (eah_value M D X). split; [apply eah_value_bound|].
      apply (proj2 (er_and_denote M classic _ _ _)). split.
      * apply (proj2 (IHt Wt (ren_term S tc) (ren_term S tw) (ren_term S tn)
          (ren_term S tB) (ren_term S tD) (eai_lift sigma) (Var 0)
          (er_extend M (eah_value M D X) rho) tau X ltac:(enc_eval A) ltac:(enc_eval A)
          ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
          (eai_lift_evaluations rho tau sigma (eah_value M D X) Hs) ltac:(enc_eval A))). exact Ht.
      * exact (proj2 (eav_graph_denote M classic HM (er_extend M (eah_value M D X) rho)
          (ren_term S tc) (ren_term S tw) (ren_term S tn) (ren_term S tB)
          (Var 0) (ren_term S out) c w n B (eah_value M D X) (eah_value M D y)
          ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
          ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)) Hv).
  - discriminate.
Qed.

Lemma eai_atom_denote ordered a b tc tw tn tB tD sigma rho tau :
  term_wf TH a = true -> term_wf TH b = true ->
  er_term_denote M rho tc c -> er_term_denote M rho tw w -> er_term_denote M rho tn n ->
  er_term_denote M rho tB B -> er_term_denote M rho tD D ->
  (forall i, er_term_denote M rho (sigma i) (eah_value M D (tau i))) ->
  (er_formula_denote M rho (eai_atom ordered tc tw tn tB tD sigma a b) <->
    exists x y, er_term_denote H tau a x /\ er_term_denote H tau b y /\
      if ordered then er_order H x y else er_equality H x y).
Proof.
  intros Wa Wb Hc Hw Hn HB HD Hs. unfold eai_atom.
  rewrite (eai_exists_denote M classic HM rho tD _ D HD).
  assert (E : forall x, er_formula_denote M (er_extend M x rho)
    (eai_exists (ren_term S tD)
      (And (eai_term_graph (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
        (ren_term S (ren_term S tn)) (ren_term S (ren_term S tB)) (ren_term S (ren_term S tD))
        (eai_lift (eai_lift sigma)) a (Var 1))
      (And (eai_term_graph (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
        (ren_term S (ren_term S tn)) (ren_term S (ren_term S tB)) (ren_term S (ren_term S tD))
        (eai_lift (eai_lift sigma)) b (Var 0))
        (if ordered then eaa_member_formula (Var 1) (Var 0) else Eq (Var 1) (Var 0))))) <->
    exists y, ~er_order M D y /\ er_formula_denote M (er_extend M y (er_extend M x rho))
      (And (eai_term_graph (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
        (ren_term S (ren_term S tn)) (ren_term S (ren_term S tB)) (ren_term S (ren_term S tD))
        (eai_lift (eai_lift sigma)) a (Var 1))
      (And (eai_term_graph (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
        (ren_term S (ren_term S tn)) (ren_term S (ren_term S tB)) (ren_term S (ren_term S tD))
        (eai_lift (eai_lift sigma)) b (Var 0))
        (if ordered then eaa_member_formula (Var 1) (Var 0) else Eq (Var 1) (Var 0))))).
  { intro x. apply (eai_exists_denote M classic HM). enc_eval A. }
  setoid_rewrite E. clear E.
  assert (F : forall (x y : eah_carrier M D),
    er_formula_denote M (er_extend M (eah_value M D y) (er_extend M (eah_value M D x) rho))
      (And (eai_term_graph (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
        (ren_term S (ren_term S tn)) (ren_term S (ren_term S tB)) (ren_term S (ren_term S tD))
        (eai_lift (eai_lift sigma)) a (Var 1))
      (And (eai_term_graph (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
        (ren_term S (ren_term S tn)) (ren_term S (ren_term S tB)) (ren_term S (ren_term S tD))
        (eai_lift (eai_lift sigma)) b (Var 0))
        (if ordered then eaa_member_formula (Var 1) (Var 0) else Eq (Var 1) (Var 0)))) <->
    er_term_denote H tau a x /\ er_term_denote H tau b y /\
      if ordered then er_order H x y else er_equality H x y).
  { intros x y. rewrite !er_and_denote by exact classic.
    pose proof (eai_lift_evaluations _ tau (eai_lift sigma) (eah_value M D y)
      (eai_lift_evaluations rho tau sigma (eah_value M D x) Hs)) as Hs2.
    rewrite (eai_term_graph_denote a Wa (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
      (ren_term S (ren_term S tn)) (ren_term S (ren_term S tB)) (ren_term S (ren_term S tD))
      (eai_lift (eai_lift sigma)) (Var 1)
      (er_extend M (eah_value M D y) (er_extend M (eah_value M D x) rho)) tau x
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
      ltac:(enc_eval A) ltac:(enc_eval A) Hs2 ltac:(enc_eval A)),
      (eai_term_graph_denote b Wb (ren_term S (ren_term S tc)) (ren_term S (ren_term S tw))
      (ren_term S (ren_term S tn)) (ren_term S (ren_term S tB)) (ren_term S (ren_term S tD))
      (eai_lift (eai_lift sigma)) (Var 0)
      (er_extend M (eah_value M D y) (er_extend M (eah_value M D x) rho)) tau y
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
      ltac:(enc_eval A) ltac:(enc_eval A) Hs2 ltac:(enc_eval A)).
    destruct ordered.
    - rewrite (eaa_member_denote M classic HM
        (er_extend M (eah_value M D y) (er_extend M (eah_value M D x) rho)) (Var 1) (Var 0)
        (eah_value M D x) (eah_value M D y) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity.
    - rewrite (er_eq_values M A
        (er_extend M (eah_value M D y) (er_extend M (eah_value M D x) rho))
        (Var 1) (Var 0) (eah_value M D x) (eah_value M D y)
        ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  split.
  - intros [x [Hx [y [Hy Hp]]]].
    exists (exist _ x Hx), (exist _ y Hy). exact (proj1 (F (exist _ x Hx) (exist _ y Hy)) Hp).
  - intros [x [y Hp]]. exists (eah_value M D x). split; [apply eah_value_bound|].
    exists (eah_value M D y). split; [apply eah_value_bound|]. now apply (proj2 (F x y)).
Qed.

Theorem eai_formula_denote p : formula_wf TH p = true ->
  forall tc tw tn tB tD sigma rho tau,
  er_term_denote M rho tc c -> er_term_denote M rho tw w -> er_term_denote M rho tn n ->
  er_term_denote M rho tB B -> er_term_denote M rho tD D ->
  (forall i, er_term_denote M rho (sigma i) (eah_value M D (tau i))) ->
  (er_formula_denote M rho (eai_formula tc tw tn tB tD sigma p) <-> er_formula_denote H tau p).
Proof.
  induction p; intros Wp tc tw tn tB tD sigma rho tau Hc Hw Hn HB HD Hs.
  - cbn [formula_wf] in Wp. apply andb_true_iff in Wp as [Wa Wb].
    exact (eai_atom_denote false t t0 tc tw tn tB tD sigma rho tau Wa Wb Hc Hw Hn HB HD Hs).
  - discriminate.
  - destruct n0; [|discriminate]. cbn [formula_wf rel2_ok] in Wp.
    apply andb_true_iff in Wp as [Wa Wb].
    exact (eai_atom_denote true t t0 tc tw tn tB tD sigma rho tau Wa Wb Hc Hw Hn HB HD Hs).
  - discriminate.
  - cbn [formula_wf] in Wp. apply andb_true_iff in Wp as [Wp Wq].
    cbn [eai_formula er_formula_denote].
    rewrite (IHp1 Wp tc tw tn tB tD sigma rho tau Hc Hw Hn HB HD Hs),
      (IHp2 Wq tc tw tn tB tD sigma rho tau Hc Hw Hn HB HD Hs). reflexivity.
  - cbn [eai_formula er_formula_denote].
    now rewrite (IHp Wp tc tw tn tB tD sigma rho tau Hc Hw Hn HB HD Hs).
  - cbn [eai_formula]. rewrite (eai_forall_denote M classic HM rho tD _ D HD). split.
    + intros Hp x. apply (proj1 (IHp Wp (ren_term S tc) (ren_term S tw) (ren_term S tn)
        (ren_term S tB) (ren_term S tD) (up_subst sigma)
        (er_extend M (eah_value M D x) rho) (er_extend H x tau)
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
        ltac:(enc_eval A) (eai_under_evaluations rho tau sigma x Hs))).
      apply Hp, eah_value_bound.
    + intros Hp x Hx. apply (proj2 (IHp Wp (ren_term S tc) (ren_term S tw) (ren_term S tn)
        (ren_term S tB) (ren_term S tD) (up_subst sigma)
        (er_extend M x rho) (er_extend H (exist _ x Hx) tau)
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
        ltac:(enc_eval A) (eai_under_evaluations rho tau sigma (exist _ x Hx) Hs))). apply Hp.
Qed.

End Interpretation.

Print Assumptions eai_exists_denote.
Print Assumptions eai_forall_denote.
Print Assumptions eai_term_graph_denote.
Print Assumptions eai_formula_denote.
