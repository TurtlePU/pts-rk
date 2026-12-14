(** Frozen word-length arithmetic in every original EA model, including
    nonstandard codes.  The search uses the displayed bounded formula. *)
From Stdlib Require Import Lists.List Setoid Morphisms.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EANativeModelLaws EANativeOrder EANativePredecessor EANativeInduction
  EANativeCodingSyntax EANativeCodingAlgebra EANativeEvalTactics
  EANativeTermAlgebra EANativeTermOrder EANativeTower EAAckermannBits
  EAAckermannHierarchySearch EAProofSyntaxV1.
Import ListNotations.
Unset Implicit Arguments.

Definition eaw_length M c n := exists e sn f,
  er_exponent M n e /\ er_successor M n sn /\ er_exponent M sn f /\
  er_order M e c /\ ~er_order M f c.
Definition eaw_above_formula := Not (le (exp2 (Var 0)) (Var 1)).

Section NativeWords.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let B := ean_model_base_laws M classic HM.

Lemma eaw_length_values rho tc tn c n e sn f :
  er_term_denote M rho tc c -> er_term_denote M rho tn n ->
  er_exponent M n e -> er_successor M n sn -> er_exponent M sn f ->
  (er_formula_denote M rho (eap_word_length_formula tc tn) <->
    er_order M e c /\ ~er_order M f c).
Proof.
  intros Hc Hn He Hsn Hf. unfold eap_word_length_formula.
  rewrite (er_and_denote M classic). change
    (er_formula_denote M rho (le (exp2 tn) tc) /\
      ~er_formula_denote M rho (le (exp2 (succ tn)) tc) <->
      er_order M e c /\ ~er_order M f c).
  rewrite (er_le_values M A rho (exp2 tn) tc e c ltac:(enc_eval A) Hc),
    (er_le_values M A rho (exp2 (succ tn)) tc f c ltac:(enc_eval A) Hc).
  reflexivity.
Qed.

Theorem eaw_length_denote rho tc tn c n :
  er_term_denote M rho tc c -> er_term_denote M rho tn n ->
  (er_formula_denote M rho (eap_word_length_formula tc tn) <-> eaw_length M c n).
Proof.
  intros Hc Hn. split.
  - intro H. destruct (er_unary_total M A 1 n) as [e He],
      (er_unary_total M A 0 n) as [sn Hsn], (er_unary_total M A 1 sn) as [f Hf].
    apply (proj1 (eaw_length_values rho tc tn c n e sn f Hc Hn He Hsn Hf)) in H.
    exists e,sn,f. tauto.
  - intros (e & sn & f & He & Hsn & Hf & Hec & Hfc).
    apply (proj2 (eaw_length_values rho tc tn c n e sn f Hc Hn He Hsn Hf)). auto.
Qed.

Theorem eaw_length_proper c c' n n' : er_equality M c c' -> er_equality M n n' ->
  (eaw_length M c n <-> eaw_length M c' n').
Proof.
  intros Ec En. pose (rho := enc_values M [c;n]). pose (tau := enc_values M [c';n']).
  rewrite <- (eaw_length_denote rho (Var 0) (Var 1) c n ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (eaw_length_denote tau (Var 0) (Var 1) c' n' ltac:(enc_eval A) ltac:(enc_eval A)).
  apply (er_formula_valuation_proper M A).
  intros [|[|i]]; [exact Ec|exact En|apply er_eq_refl, A].
Qed.

Theorem eaw_length_bound c n : eaw_length M c n -> er_order M n c.
Proof. intros (e & sn & f & He & Hsn & Hf & Hec & Hfc).
  exact (ean_order_transitive M classic HM n e c
    (ent_exponent_index_le M classic HM n e He) Hec). Qed.

Theorem eaw_length_nonzero c n : eaw_length M c n -> ~er_zero M c.
Proof.
  intros (e & sn & f & He & Hsn & Hf & Hec & Hfc) Hzero.
  apply (ean_exponent_nonzero M classic HM n e He).
  exact (proj2 (er_zero_proper M A e c (proj1 (erb_order_zero M B e c Hzero) Hec)) Hzero).
Qed.

Theorem eaw_length_unique c m n : eaw_length M c m -> eaw_length M c n -> er_equality M m n.
Proof.
  intros (em & sm & fm & Hem & Hsm & Hfm & Hemc & Hfmc)
    (en & sn & fn & Hen & Hsn & Hfn & Henc & Hfnc).
  destruct (ean_order_total M classic HM m n) as [Hmn|Hnm].
  - destruct (ean_order_discrete M classic HM m n sm Hsm Hmn) as [E|Hs]; [exact E|].
    exfalso. apply Hfmc. exact (ean_order_transitive M classic HM fm en c
      (ean_exponent_monotone M classic HM sm n fm en Hfm Hen Hs) Henc).
  - destruct (ean_order_discrete M classic HM n m sn Hsn Hnm) as [E|Hs];
      [exact (er_eq_sym M A n m E)|].
    exfalso. apply Hfnc. exact (ean_order_transitive M classic HM fn em c
      (ean_exponent_monotone M classic HM sn m fn em Hfn Hem Hs) Hemc).
Qed.

Lemma eaw_above_denote rho c n e : rho 0 = c -> er_exponent M n e ->
  (er_formula_denote M (er_extend M n rho) eaw_above_formula <-> ~er_order M e c).
Proof.
  intros Hr He. unfold eaw_above_formula. change
    (~er_formula_denote M (er_extend M n rho) (le (exp2 (Var 0)) (Var 1)) <-> ~er_order M e c).
  rewrite (er_le_values M A (er_extend M n rho) (exp2 (Var 0)) (Var 1) e c
    ltac:(enc_eval A) ltac:(rewrite <- Hr; exact (er_var_eval M A (er_extend M n rho) 1))). reflexivity.
Qed.

Theorem eaw_length_total c : ~er_zero M c -> exists n, er_order M n c /\ eaw_length M c n.
Proof.
  intro Hnz. pose (rho := enc_values M [c]).
  destruct (er_unary_total M A 1 c) as [ec Hec].
  assert (Hcc : er_formula_denote M (er_extend M c rho) eaw_above_formula).
  { apply (proj2 (eaw_above_denote rho c c ec eq_refl Hec)).
    exact (ent_exp_fits_self M classic HM c ec Hec). }
  destruct (eah_bounded_minimum M classic HM eaw_above_formula rho c eq_refl Hcc)
    as (m & Hmc & Hm & Hmin).
  destruct (er_unary_total M A 1 m) as [fm Hfm].
  apply (proj1 (eaw_above_denote rho c m fm eq_refl Hfm)) in Hm.
  assert (Hmnz : ~er_zero M m).
  { intro Hmz. destruct (er_unary_total M A 0 m) as [one Hone].
    pose proof (erb_exp_zero M B m one fm Hmz Hone Hfm) as Efmone.
    assert (Honec : er_order M one c).
    { destruct (ean_predecessor_cases M classic HM c) as [Hz|[b [Hb Hbc]]]; [contradiction|].
      exact (proj1 (ean_successor_order M classic HM m b one c Hone Hbc)
        (ean_zero_le M classic HM m b Hmz)). }
    apply Hm. exact (proj2 (er_order_proper M A fm one c c
      Efmone (er_eq_refl M A c)) Honec). }
  destruct (ean_predecessor M classic HM m Hmnz) as [n Hnm].
  assert (Hnc : er_order M n c).
  { exact (ean_order_transitive M classic HM n m c (ean_successor_le M classic HM n m Hnm) Hmc). }
  destruct (er_unary_total M A 1 n) as [en Hen].
  assert (Henc : er_order M en c).
  { apply classic. intro Hnot. apply (ean_successor_strict M classic HM n m Hnm).
    apply (Hmin n Hnc). exact (proj2 (eaw_above_denote rho c n en eq_refl Hen) Hnot). }
  exists n. split; [exact Hnc|]. exists en,m,fm. auto.
Qed.

End NativeWords.
Print Assumptions eaw_length_denote.
Print Assumptions eaw_length_unique.
Print Assumptions eaw_length_total.
