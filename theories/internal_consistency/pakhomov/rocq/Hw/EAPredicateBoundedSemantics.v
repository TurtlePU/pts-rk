(** Full-model equivalence and cut soundness for the guarded bounded
    normalization. The cap check is essential under negative connectives. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  SumRelationalSemantics EAPredicateNormalization EAPredicateCut
  EAPredicateBoundedTerms EAPredicateBoundedTermSemantics EAPredicateBoundedSyntax
  EAPredicateBoundedBounds.
Unset Implicit Arguments.

Lemma epb_binary_atom_denote M (classic : sum_classical) ordered a b f cap rho :
  sum_rel_denote M (fun _ => True) rho (epb_binary_atom ordered a b f cap) <->
  exists x y, epb_term_eval M (fun i => rho (f i)) a (rho cap) x /\
    epb_term_eval M (fun i => rho (f i)) b (rho cap) y /\
    (if ordered then er_order M x y else er_equality M x y).
Proof.
  unfold epb_binary_atom. rewrite (epb_bounded_exists_full M classic).
  setoid_rewrite (epb_bounded_exists_full M classic).
  repeat setoid_rewrite (sum_rel_and M classic).
  repeat setoid_rewrite (epb_term_graph_denote M classic).
  cbn [epn_lift_slots er_extend].
  pose proof (epb_term_eval_bound M (fun i => rho (f i)) a (rho cap)) as HA.
  pose proof (epb_term_eval_bound M (fun i => rho (f i)) b (rho cap)) as HB.
  destruct ordered; cbn [sum_rel_denote sum_rel_term le]; firstorder.
Qed.

Lemma epb_binary_atom_complete M (classic : sum_classical) ordered a b f cap rho :
  (forall v, er_term_denote M (fun i => rho (f i)) a v ->
    epb_term_eval M (fun i => rho (f i)) a (rho cap) v) ->
  (forall v, er_term_denote M (fun i => rho (f i)) b v ->
    epb_term_eval M (fun i => rho (f i)) b (rho cap) v) ->
  (sum_rel_denote M (fun _ => True) rho (epb_binary_atom ordered a b f cap) <->
    exists x y, er_term_denote M (fun i => rho (f i)) a x /\
      er_term_denote M (fun i => rho (f i)) b y /\
      (if ordered then er_order M x y else er_equality M x y)).
Proof.
  intros Ha Hb. rewrite (epb_binary_atom_denote M classic). split; intros [x [y [Hx [Hy Hxy]]]];
    exists x,y; split.
  - exact (epb_term_eval_sound M a _ _ x Hx).
  - split; [exact (epb_term_eval_sound M b _ _ y Hy)|exact Hxy].
  - exact (Ha x Hx).
  - split; [exact (Hb y Hy)|exact Hxy].
Qed.

Theorem epb_formula_denote M (classic : sum_classical) p :
  formula_wf TEA p = true -> epb_quantifier_freeb p = true -> forall f cap rho,
  epb_formula_ready M (fun i => rho (f i)) p (rho cap) ->
  (sum_rel_denote M (fun _ => True) rho (epb_formula p f cap) <->
    er_formula_denote M (fun i => rho (f i)) p).
Proof.
  induction p; intros Hw HQ f cap rho Hr; cbn [formula_wf] in Hw;
    cbn [epb_quantifier_freeb] in HQ; cbn [epb_formula_ready] in Hr.
  - exact (epb_binary_atom_complete M classic false t t0 f cap rho (proj1 Hr) (proj2 Hr)).
  - discriminate.
  - destruct n; [|discriminate].
    exact (epb_binary_atom_complete M classic true t t0 f cap rho (proj1 Hr) (proj2 Hr)).
  - discriminate.
  - apply andb_true_iff in Hw as [Hp Hq]. apply andb_true_iff in HQ as [Qp Qq].
    destruct Hr as [Rp Rq]. cbn [epb_formula sum_rel_denote er_formula_denote].
    now rewrite (IHp1 Hp Qp f cap rho Rp), (IHp2 Hq Qq f cap rho Rq).
  - cbn [epb_formula sum_rel_denote er_formula_denote]. now rewrite (IHp Hw HQ f cap rho Hr).
  - discriminate.
Qed.

Section CheckedMatrices.
Context (M : ea_rel_structure) (classic : sum_classical) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem epb_matrix_denote p f cap rho : formula_wf TEA p = true -> epb_quantifier_freeb p = true ->
  (sum_rel_denote M (fun _ => True) rho (epb_matrix p f cap) <->
    er_term_denote M (fun i => rho (f i)) (epb_formula_bound p) (rho cap) /\
    er_formula_denote M (fun i => rho (f i)) p).
Proof.
  intros Hw HQ. unfold epb_matrix. rewrite (sum_rel_and M classic), (epb_term_graph_denote M classic).
  split.
  - intros [HG H]. pose proof (epb_term_eval_sound M (epb_formula_bound p) _ _ _ HG) as HB.
    split; [exact HB|]. apply (proj1 (epb_formula_denote M classic p Hw HQ f cap rho
      (proj1 (epb_formula_bound_ready M classic HM p _ _ HB)))), H.
  - intros [HB H]. destruct (epb_formula_bound_ready M classic HM p _ _ HB) as [HR HG].
    split; [exact HG|]. apply (proj2 (epb_formula_denote M classic p Hw HQ f cap rho HR)), H.
Qed.

Theorem epb_existential_denote p rho : formula_wf TEA p = true -> epb_quantifier_freeb p = true ->
  (sum_rel_denote M (fun _ => True) rho (epb_existential_formula p) <-> er_formula_denote M rho p).
Proof.
  intros Hw HQ. unfold epb_existential_formula. rewrite (epn_ex_denote M classic).
  setoid_rewrite (fun C => epb_matrix_denote p S 0 (er_extend M C rho) Hw HQ).
  cbn [er_extend]. split; [intros [C [_ [HC H]]]; exact H|].
  intro H. destruct (er_term_total M A rho (epb_formula_bound p)) as [C HC]. exists C. auto.
Qed.

Theorem epb_normalize_qf_denote p q rho : epb_normalize_qf p = Some q ->
  (sum_rel_denote M (fun _ => True) rho q <-> er_formula_denote M rho p).
Proof.
  intro H. apply epb_normalize_qf_guard in H as [HD [HQ ->]].
  apply delta0b_correct in HD as [Hw _]. now apply epb_existential_denote.
Qed.

Theorem epb_matrix_cut_sound D p n m f cap rho : epn_initial_segment M D ->
  formula_wf TEA p = true -> epb_quantifier_freeb p = true -> scoped n p = true ->
  (forall i, i < n -> f i < m) -> cap < m -> epn_values_in M D m rho ->
  sum_rel_denote M D rho (epb_matrix p f cap) -> er_formula_denote M (fun i => rho (f i)) p.
Proof.
  intros HD Hw HQ Hs Hf HC Hvals H.
  pose proof (epb_matrix_delta0 p f cap) as HG. apply delta0b_correct in HG as [WG BG].
  apply (proj1 (epn_bounded_absolute M D (epb_matrix p f cap) HD BG WG m rho
    (epb_matrix_scoped p n m f cap Hs Hf HC) Hvals)) in H.
  exact (proj2 (proj1 (epb_matrix_denote p f cap rho Hw HQ) H)).
Qed.

Theorem epb_existential_cut_sound D p n rho : epn_initial_segment M D ->
  formula_wf TEA p = true -> epb_quantifier_freeb p = true -> scoped n p = true ->
  epn_values_in M D n rho ->
  sum_rel_denote M D rho (epb_existential_formula p) -> er_formula_denote M rho p.
Proof.
  intros HD Hw HQ Hs Hvals H. apply (proj1 (epn_ex_denote M classic D rho _)) in H as [C [HC H]].
  exact (epb_matrix_cut_sound D p n (S n) S 0 (er_extend M C rho) HD Hw HQ Hs
    ltac:(intros; lia) ltac:(lia)
    ltac:(intros [|i] Hi; cbn [er_extend]; [exact HC|apply Hvals; lia]) H).
Qed.

End CheckedMatrices.

Lemma epb_all_scoped k n p : scoped n (epn_all k p) = scoped (k+n) p.
Proof. revert n. induction k; intro n; cbn; [reflexivity|].
  rewrite IHk. now rewrite Nat.add_succ_r. Qed.

Definition epb_negative_sentence k p := epn_negative_sentence (S k) (epb_matrix p S 0).

Theorem epb_negative_sentence_guard k p : scoped k p = true ->
  pi1_pred_sentenceb (epb_negative_sentence k p) = true.
Proof.
  intro Hs. pose proof (epb_matrix_delta0 p S 0) as HG.
  unfold delta0b in HG. apply andb_true_iff in HG as [WG BG].
  unfold pi1_pred_sentenceb, epb_negative_sentence. apply andb_true_iff. split.
  - apply andb_true_iff. split.
    + apply epn_all_language. exact WG.
    + unfold closed, epn_negative_sentence. rewrite epb_all_scoped, Nat.add_0_r.
      apply (epb_matrix_scoped p k (S k) S 0 Hs); intros; lia.
  - now apply epn_negative_matrix.
Qed.

Print Assumptions epb_matrix_denote.
Print Assumptions epb_existential_denote.
Print Assumptions epb_normalize_qf_denote.
Print Assumptions epb_matrix_cut_sound.
Print Assumptions epb_existential_cut_sound.
Print Assumptions epb_negative_sentence_guard.
