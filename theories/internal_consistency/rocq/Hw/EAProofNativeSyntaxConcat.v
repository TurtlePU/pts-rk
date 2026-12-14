(** Total concatenation and reassociation for arbitrary native sentinel
    words.  This is arithmetic algebra, with no tree-typing premise. *)
From Stdlib Require Import Lists.List Setoid Morphisms Ring.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativePredecessor EANativeCodingSyntax
  EANativeEvalTactics EANativeTermAlgebra EANativeTermOrder EANativeAdditionOrder
  EANativeCodingAlgebra EAProofSyntaxV1 EAProofNativeWords EAProofNativeWordsFork
  EAProofNativeSyntaxWords EAProofNativeSyntaxValues.
Import ListNotations.
Unset Implicit Arguments.

Section NativeConcat.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Section Polynomial.
Variable rho : er_valuation M.
Add Ring eas_concat_semiring : (ent_semiring_theory M classic HM rho).
Lemma eas_append_predecessor_equation a b n : ent_equal M A rho
  (add (add (mul a (exp2 n)) b) (exp2 n))
  (add (mul (succ a) (exp2 n)) b).
Proof. setoid_rewrite (ent_successor_as_add_one M HM rho a). unfold A. ring. Qed.
Lemma eas_concat_reassociate_equation a b c d e f u v :
  ent_equal M A rho (add d u) (add (mul a u) b) ->
  ent_equal M A rho (add e v) (add (mul d v) c) ->
  ent_equal M A rho (add f v) (add (mul b v) c) ->
  ent_equal M A rho (add e (mul u v)) (add (mul a (mul u v)) f).
Proof.
  intros E1 E2 E3. apply (ent_add_cancel_right M classic HM rho _ _ v).
  transitivity (add (mul (add d u) v) c).
  - transitivity (add (add e v) (mul u v)); [unfold A; ring|].
    setoid_rewrite E2. unfold A. ring.
  - setoid_rewrite E1.
    transitivity (add (mul a (mul u v)) (add (mul b v) c)); [unfold A; ring|].
    setoid_rewrite <- E3. unfold A. ring.
Qed.
End Polynomial.

Theorem eas_append_total a b n : ~er_zero M a -> eaw_length M b n ->
  exists c, eas_append_values M a b n c.
Proof.
  intros Ha Hlen. destruct (ean_predecessor M classic HM a Ha) as [ap Hap].
  pose (rho := enc_values M [ap;a;b;n]).
  pose (out := add (mul (Var 0) (exp2 (Var 3))) (Var 2)).
  destruct (er_term_total M A rho out) as [c Hc]. exists c.
  apply (proj1 (eas_append_values_denote M classic HM rho (Var 1) (Var 2) (Var 3) out a b n c
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) Hc)).
  apply (eaw_append_exposed M classic HM). split.
  - unfold ent_equal. rewrite (enc_eq_value M A rho (Var 1) zero a ltac:(enc_eval A)). exact Ha.
  - split.
    + apply (proj2 (eaw_length_denote M classic HM rho (Var 2) (Var 3) b n
        ltac:(enc_eval A) ltac:(enc_eval A))), Hlen.
    + assert (E : ent_equal M A rho (Var 1) (succ (Var 0))).
      { exact (er_eq_same_value M A rho (Var 1) (succ (Var 0)) a ltac:(enc_eval A) ltac:(enc_eval A)). }
      setoid_rewrite E. apply eas_append_predecessor_equation.
Qed.

Theorem eas_concat_total a b : ~er_zero M a -> ~er_zero M b -> exists c, eas_concat_values M a b c.
Proof.
  intros Ha Hb. destruct (eaw_length_total M classic HM b Hb) as [n [_ Hn]].
  destruct (eas_append_total a b n Ha Hn) as [c Hc]. exists c,n. exact Hc.
Qed.
Theorem eas_concat_nonzero a b c : eas_concat_values M a b c -> ~er_zero M c.
Proof.
  intros [nb H]. destruct (eaw_length_total M classic HM a (proj1 H)) as [na [_ Hna]],
    (er_binary_total M A 0 na nb) as [n Hn].
  apply (eaw_length_nonzero M classic HM c n).
  exact (eas_append_values_length M classic HM a b na nb c n Hna H Hn).
Qed.

Theorem eas_append_associate rho a b c d e f nb nc :
  er_formula_denote M rho (eap_append_formula a b nb d) ->
  er_formula_denote M rho (eap_append_formula d c nc e) ->
  er_formula_denote M rho (eap_append_formula b c nc f) ->
  er_formula_denote M rho (eap_append_formula a f (add nb nc) e).
Proof.
  intros H1 H2 H3. pose proof H1 as H1'.
  apply (eaw_append_exposed M classic HM) in H1' as [Hnz [Hlb E1]].
  pose proof (eas_append_length M classic HM rho b c nb nc f Hlb H3) as Hlf.
  apply (eaw_append_exposed M classic HM) in H2 as [_ [_ E2]].
  apply (eaw_append_exposed M classic HM) in H3 as [_ [_ E3]].
  apply (eaw_append_exposed M classic HM). split; [exact Hnz|]. split; [exact Hlf|].
  setoid_rewrite (ent_exp_add M classic HM rho nb nc).
  exact (eas_concat_reassociate_equation rho a b c d e f (exp2 nb) (exp2 nc) E1 E2 E3).
Qed.

Theorem eas_concat_associate a b c d e : eas_concat_values M a b d -> eas_concat_values M d c e ->
  exists f, eas_concat_values M b c f /\ eas_concat_values M a f e.
Proof.
  intros [nb H1] [nc H2].
  destruct (eas_append_total b c nc
    (eaw_length_nonzero M classic HM b nb (proj1 (proj2 H1))) (proj1 (proj2 H2))) as [f H3].
  exists f. split; [now exists nc|].
  destruct (er_binary_total M A 0 nb nc) as [n Hn]. exists n.
  pose (rho := enc_values M [a;b;c;d;e;f;nb;nc]).
  apply (proj1 (eas_append_values_denote M classic HM rho (Var 0) (Var 5)
    (add (Var 6) (Var 7)) (Var 4) a f n e
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))).
  apply (eas_append_associate rho (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7)).
  - apply (proj2 (eas_append_values_denote M classic HM rho (Var 0) (Var 1) (Var 6) (Var 3) a b nb d
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), H1.
  - apply (proj2 (eas_append_values_denote M classic HM rho (Var 3) (Var 2) (Var 7) (Var 4) d c nc e
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), H2.
  - apply (proj2 (eas_append_values_denote M classic HM rho (Var 1) (Var 2) (Var 7) (Var 5) b c nc f
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), H3.
Qed.

End NativeConcat.
Print Assumptions eas_append_total.
Print Assumptions eas_concat_total.
Print Assumptions eas_concat_associate.
