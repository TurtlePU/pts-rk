(** Reassociation of native constructor words and arbitrary suffixes.
    The leading Fork bit is separated without asserting untyped parsing. *)
From Stdlib Require Import Lists.List NArith.NArith Setoid Morphisms Ring.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeCodingSyntax
  EANativeEvalTactics EANativeTermAlgebra EANativeAdditionOrder EANativeCodingAlgebra
  EAProofSyntaxV1 EAProofSyntaxPatterns EAProofNativeWords EAProofNativeWordsFork
  EAProofNativeSyntaxValues EAProofNativeSyntaxConcat EAProofNativeSyntaxPrefix
  EAProofNativeSyntaxFork EAProofNativeAtomsSmall EAProofNativeAtomsBounds.
Import ListNotations.
Unset Implicit Arguments.

Section NativeExtension.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Section Polynomial.
Variable rho : er_valuation M.
Add Ring eas_extension_semiring : (ent_semiring_theory M classic HM rho).
Lemma eas_true_append_equation a n p :
  ent_equal M A rho p (add a (mul (succ one) (exp2 n))) <->
  ent_equal M A rho (add p (exp2 n)) (add (mul (eap_literal 3%N) (exp2 n)) a).
Proof.
  setoid_rewrite (eas_literal_small M HM rho).
  change (ent_equal M A rho p (add a (mul (succ one) (exp2 n))) <->
    ent_equal M A rho (add p (exp2 n)) (add (mul (succ (succ (succ zero))) (exp2 n)) a)).
  setoid_rewrite (ent_successor_as_add_one M HM rho).
  setoid_rewrite (ent_successor_as_add_one M HM rho one).
  split; intro E.
  - setoid_rewrite E. unfold A. ring.
  - apply (ent_add_cancel_right M classic HM rho _ _ (exp2 n)).
    transitivity (add (mul (add (add one one) one) (exp2 n)) a);
      [exact E|unfold A; ring].
Qed.
End Polynomial.

Theorem eas_true_prefix_append rho a n p three :
  er_term_denote M rho (eap_literal 3%N) three -> eaw_length M a n ->
  (eas_true_prefix_values M a n p <-> eas_append_values M three a n p).
Proof.
  intros Hthree Hlen. pose (tau := enc_values M [a;n;p]).
  assert (Hthree' : er_term_denote M tau (eap_literal 3%N) three).
  { apply (proj1 (eas_literal_valuation M rho tau 3%N three)), Hthree. }
  rewrite <- (eas_append_values_denote M classic HM tau (eap_literal 3%N) (Var 0) (Var 1) (Var 2)
    three a n p Hthree' ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    (eaw_append_exposed M classic HM),
    (eaw_length_denote M classic HM tau (Var 0) (Var 1) a n ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (eas_true_append_equation tau (Var 0) (Var 1) (Var 2)).
  assert (Hnz : ~ent_equal M A tau (eap_literal 3%N) zero).
  { setoid_rewrite (eas_literal_small M HM tau).
    exact (eas_successor_not_zero M HM tau (succ (succ zero))). }
  unfold ent_equal. rewrite (enc_eq_value M A tau (Var 2)
    (add (Var 0) (mul (succ one) (exp2 (Var 1)))) p ltac:(enc_eval A)),
    (eas_true_prefix_denote M classic HM tau (Var 0) (Var 1) a n p ltac:(enc_eval A) ltac:(enc_eval A)).
  tauto.
Qed.

Theorem eas_true_prefix_word rho a n p : eaw_length M a n ->
  (eas_true_prefix_values M a n p <-> eas_prefix M rho [true] a p).
Proof.
  intro Hlen. destruct (er_term_total M A rho (eap_literal 3%N)) as [three Hthree].
  rewrite (eas_true_prefix_append rho a n p three Hthree Hlen),
    (eas_prefix_given M classic HM rho [true] three a p Hthree).
  split; [intro H; now exists n|]. intros [n' H].
  apply (proj1 (eas_append_values_proper M classic HM three a n' p three a n p
    (er_eq_refl M A three) (er_eq_refl M A a)
    (eaw_length_unique M classic HM a n' n (proj1 (proj2 H)) Hlen) (er_eq_refl M A p))), H.
Qed.

Theorem eas_fork_split rho a b c : eas_fork_values M a b c ->
  exists middle, eas_concat_values M a b middle /\ eas_prefix M rho [true] middle c.
Proof.
  intros [n [p [Hlen [Hp Hcat]]]].
  apply (proj1 (eas_true_prefix_word rho a n p Hlen)) in Hp.
  destruct Hp as [three [Hthree Hp]].
  destruct (eas_concat_associate M classic HM three a b p c Hp Hcat) as [middle [Hmid Hout]].
  exists middle. split; [exact Hmid|]. exists three. auto.
Qed.

Theorem eas_prefix_extend rho bits a c suffix output :
  eas_prefix M rho bits a c -> eas_concat_values M c suffix output ->
  exists extended, eas_concat_values M a suffix extended /\ eas_prefix M rho bits extended output.
Proof.
  intros [prefix [Hprefix H]] Hout.
  destruct (eas_concat_associate M classic HM prefix a suffix c output H Hout) as [extended [He Hpe]].
  exists extended. split; [exact He|]. exists prefix. auto.
Qed.

Theorem eas_prefix_output_unique rho bits a c d :
  eas_prefix M rho bits a c -> eas_prefix M rho bits a d -> er_equality M c d.
Proof.
  destruct (er_term_total M A rho (eap_literal (word_code bits))) as [p Hp].
  rewrite !(eas_prefix_given M classic HM rho bits p _ _ Hp).
  apply eas_concat_output_unique; assumption.
Qed.

Theorem eas_prefix_suffix_bound rho bits a c : eas_prefix M rho bits a c -> er_order M a c.
Proof. intros [p [_ H]]. exact (eana_concat_right_bound M classic HM p a c H). Qed.

Theorem eas_fork_output_unique (rho : er_valuation M) a b c d :
  eas_fork_values M a b c -> eas_fork_values M a b d -> er_equality M c d.
Proof.
  intros Hc Hd. destruct (eas_fork_split rho a b c Hc) as [u [Hu Huc]],
    (eas_fork_split rho a b d Hd) as [v [Hv Hvd]].
  apply (proj2 (eas_prefix_proper M classic HM rho [true] u d v d
    (eas_concat_output_unique M classic HM a b u v Hu Hv) (er_eq_refl M A d))) in Hvd.
  exact (eas_prefix_output_unique rho [true] u c d Huc Hvd).
Qed.

End NativeExtension.
Print Assumptions eas_true_prefix_word.
Print Assumptions eas_fork_split.
Print Assumptions eas_fork_output_unique.
