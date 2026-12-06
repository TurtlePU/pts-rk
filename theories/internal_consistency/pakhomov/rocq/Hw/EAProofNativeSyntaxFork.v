(** Literal Fork graphs with a fixed left header are native word prefixes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Setoid Morphisms.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeOrder EANativeCodingSyntax EANativeEvalTactics EANativeTermAlgebra
  EAProofSyntaxV1 EAProofSyntaxAtoms EAProofSyntaxPatterns
  EAProofNativeWords EAProofNativeWordsFork EAProofNativeWordsBounds
  EAProofNativeSyntaxWords EAProofNativeSyntaxValues EAProofNativeSyntaxPrefix
  EAProofNativeAtomsSmall EAProofNativeSyntaxLiteral.
Import ListNotations.
Unset Implicit Arguments.

Definition eas_true_prefix_values M a n p := exists e d,
  er_exponent M n e /\ er_addition M e e d /\ er_addition M a d p.
Definition eas_fork_values M a b c := exists n p,
  eaw_length M a n /\ eas_true_prefix_values M a n p /\ eas_concat_values M p b c.

Section NativeForkPrefix.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eas_closed_term_valuation t : scoped_term 0 t = true -> forall rho tau v,
  er_term_denote M rho t v <-> er_term_denote M tau t v.
Proof.
  induction t; cbn [scoped_term]; intro H; try discriminate; intros rho tau v;
    cbn [er_term_denote]; try reflexivity.
  - setoid_rewrite (IHt H rho tau). reflexivity.
  - apply andb_true_iff in H as [Ha Hb].
    setoid_rewrite (IHt1 Ha rho tau). setoid_rewrite (IHt2 Hb rho tau). reflexivity.
Qed.
Lemma eas_literal_valuation rho tau n v :
  er_term_denote M rho (eap_literal n) v <-> er_term_denote M tau (eap_literal n) v.
Proof. apply eas_closed_term_valuation, eap_literal_scoped. Qed.
Lemma eas_prefix_valuation rho tau bits b c : eas_prefix M rho bits b c <-> eas_prefix M tau bits b c.
Proof. unfold eas_prefix. setoid_rewrite (eas_literal_valuation rho tau). reflexivity. Qed.

Lemma eas_true_prefix_denote rho ta tn a n p : er_term_denote M rho ta a -> er_term_denote M rho tn n ->
  (er_term_denote M rho (add ta (mul (succ one) (exp2 tn))) p <-> eas_true_prefix_values M a n p).
Proof.
  intros Ha Hn. assert (E : ent_equal M A rho
    (add ta (mul (succ one) (exp2 tn))) (add ta (add (exp2 tn) (exp2 tn)))).
  { setoid_rewrite (eaw_twice_exp M classic HM rho). reflexivity. }
  rewrite (er_equal_term_evaluations M A rho _ _ E p),
    (erv_binary_left M A rho 0 ta (add (exp2 tn) (exp2 tn)) a p Ha).
  unfold eas_true_prefix_values. split.
  - intros [d [Hd Hap]]. destruct (er_unary_total M A 1 n) as [e He].
    apply (proj1 (erv_binary M A rho 0 (exp2 tn) (exp2 tn) e e d ltac:(enc_eval A) ltac:(enc_eval A))) in Hd.
    exists e,d. auto.
  - intros [e [d [He [Hd Hap]]]]. exists d. split; [enc_eval A|exact Hap].
Qed.

Lemma eas_true_prefix_index_proper a n n' p : er_equality M n n' ->
  (eas_true_prefix_values M a n p <-> eas_true_prefix_values M a n' p).
Proof.
  intro E. unfold eas_true_prefix_values. split; intros [e [d [He [Hd Hp]]]]; exists e,d;
    split; [|auto| |auto].
  - exact (proj1 (er_unary_proper M A 1 n n' e e E (er_eq_refl M A e)) He).
  - exact (proj2 (er_unary_proper M A 1 n n' e e E (er_eq_refl M A e)) He).
Qed.

Theorem eas_fork_values_denote rho ta tb tc a b c :
  er_term_denote M rho ta a -> er_term_denote M rho tb b -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_fork_formula ta tb tc) <-> eas_fork_values M a b c).
Proof.
  intros Ha Hb Hc. unfold eap_fork_formula.
  rewrite (enc_bounded_exists_denote M classic A rho ta _ a Ha).
  assert (E : forall n, er_formula_denote M (er_extend M n rho)
    (bounded_exists (ren_term S tb)
      (And (eap_word_length_formula (ren_term S (ren_term S ta)) (Var 1))
        (eap_append_formula (add (ren_term S (ren_term S ta)) (mul (succ one) (exp2 (Var 1))))
          (ren_term S (ren_term S tb)) (Var 0) (ren_term S (ren_term S tc))))) <->
    eaw_length M a n /\ exists p, eas_true_prefix_values M a n p /\ eas_concat_values M p b c).
  { intro n. rewrite (enc_bounded_exists_denote M classic A (er_extend M n rho) (ren_term S tb) _ b ltac:(enc_eval A)).
    split.
    - intros [nb [Hnb H]]. apply (er_and_denote M classic) in H as [Hlen Happ].
      apply (proj1 (eaw_length_denote M classic HM (er_extend M nb (er_extend M n rho))
        (ren_term S (ren_term S ta)) (Var 1) a n ltac:(enc_eval A) ltac:(enc_eval A))) in Hlen.
      destruct (er_term_total M A (er_extend M nb (er_extend M n rho))
        (add (ren_term S (ren_term S ta)) (mul (succ one) (exp2 (Var 1))))) as [p Hp].
      split; [exact Hlen|]. exists p. split.
      + apply (proj1 (eas_true_prefix_denote (er_extend M nb (er_extend M n rho))
          (ren_term S (ren_term S ta)) (Var 1) a n p ltac:(enc_eval A) ltac:(enc_eval A))), Hp.
      + exists nb. apply (proj1 (eas_append_values_denote M classic HM (er_extend M nb (er_extend M n rho))
          (add (ren_term S (ren_term S ta)) (mul (succ one) (exp2 (Var 1))))
          (ren_term S (ren_term S tb)) (Var 0) (ren_term S (ren_term S tc))
          p b nb c Hp ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), Happ.
    - intros [Hlen [p [Hp [nb Happ]]]]. exists nb. split.
      + exact (eaw_length_bound M classic HM b nb (proj1 (proj2 Happ))).
      + apply (er_and_denote M classic). split.
        * apply (proj2 (eaw_length_denote M classic HM (er_extend M nb (er_extend M n rho))
            (ren_term S (ren_term S ta)) (Var 1) a n ltac:(enc_eval A) ltac:(enc_eval A))), Hlen.
        * apply (proj2 (eas_append_values_denote M classic HM (er_extend M nb (er_extend M n rho))
            (add (ren_term S (ren_term S ta)) (mul (succ one) (exp2 (Var 1))))
            (ren_term S (ren_term S tb)) (Var 0) (ren_term S (ren_term S tc)) p b nb c
            (proj2 (eas_true_prefix_denote (er_extend M nb (er_extend M n rho))
              (ren_term S (ren_term S ta)) (Var 1) a n p ltac:(enc_eval A) ltac:(enc_eval A)) Hp)
            ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), Happ. }
  setoid_rewrite E. unfold eas_fork_values. split.
  - intros [n [_ [Hlen [p [Hp Hcat]]]]]. exists n,p. auto.
  - intros [n [p [Hlen [Hp Hcat]]]]. exists n. split; [exact (eaw_length_bound M classic HM a n Hlen)|].
    split; [exact Hlen|]. exists p. auto.
Qed.

Lemma eas_literal_cons_true_equation rho bs : ent_equal M A rho
  (add (eap_literal (word_code bs)) (mul (succ one) (exp2 (eap_small (length bs)))))
  (eap_literal (word_code (true::bs))).
Proof.
  setoid_rewrite (eas_literal_small M HM rho). setoid_rewrite (eas_small_exp M HM rho).
  change (ent_equal M A rho
    (add (eap_small (N.to_nat (word_code bs))) (mul (eap_small 2) (eap_small (2^length bs))))
    (eap_small (N.to_nat (word_code (true::bs))))).
  setoid_rewrite (eas_small_mul M HM rho). setoid_rewrite (eas_small_add M HM rho).
  apply (proj2 (eas_small_equal M HM rho _ _)).
  pose proof (f_equal N.to_nat (eap_word_code_cons_true bs)) as E.
  unfold pow2 in E. rewrite N2Nat.inj_add, N2Nat.inj_mul, N2Nat.inj_pow, Nat2N.id in E. symmetry. exact E.
Qed.

Theorem eas_literal_true_prefix rho bs a n p :
  er_term_denote M rho (eap_literal (word_code bs)) a -> eaw_length M a n ->
  (eas_true_prefix_values M a n p <-> er_term_denote M rho (eap_literal (word_code (true::bs))) p).
Proof.
  intros Ha Hlen. destruct (er_term_total M A rho (eap_small (length bs))) as [k Hk].
  pose proof (eaw_length_unique M classic HM a n k Hlen
    (eas_literal_length_value M classic HM rho bs a k Ha Hk)) as En.
  rewrite (eas_true_prefix_index_proper a n k p En),
    <- (eas_true_prefix_denote rho (eap_literal (word_code bs)) (eap_small (length bs)) a k p Ha Hk).
  exact (er_equal_term_evaluations M A rho _ _ (eas_literal_cons_true_equation rho bs) p).
Qed.

Theorem eas_fork_fixed_prefix rho bs ta tb tc a b c :
  er_term_denote M rho ta a -> er_term_denote M rho (eap_literal (word_code bs)) a ->
  er_term_denote M rho tb b -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_fork_formula ta tb tc) <-> eas_prefix M rho (true::bs) b c).
Proof.
  intros Ha Hliteral Hb Hc. rewrite (eas_fork_values_denote rho ta tb tc a b c Ha Hb Hc).
  split.
  - intros [n [p [Hlen [Hp Hcat]]]]. exists p. split; [|exact Hcat].
    apply (proj1 (eas_literal_true_prefix rho bs a n p Hliteral Hlen)), Hp.
  - intros [p [Hp Hcat]]. destruct (er_term_total M A rho (eap_small (length bs))) as [n Hn].
    pose proof (eas_literal_length_value M classic HM rho bs a n Hliteral Hn) as Hlen.
    exists n,p. split; [exact Hlen|]. split; [|exact Hcat].
    apply (proj2 (eas_literal_true_prefix rho bs a n p Hliteral Hlen)), Hp.
Qed.

Theorem eas_fork_values_fixed_prefix rho bs a b c :
  er_term_denote M rho (eap_literal (word_code bs)) a ->
  (eas_fork_values M a b c <-> eas_prefix M rho (true::bs) b c).
Proof.
  intro Ha. pose (tau := enc_values M [a;b;c]).
  rewrite <- (eas_fork_values_denote tau (Var 0) (Var 1) (Var 2) a b c
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  rewrite (eas_fork_fixed_prefix tau bs (Var 0) (Var 1) (Var 2) a b c
    ltac:(enc_eval A) (proj1 (eas_literal_valuation rho tau _ a) Ha) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply eas_prefix_valuation.
Qed.

Theorem eas_fork_values_bounds a b c : eas_fork_values M a b c -> er_order M a c /\ er_order M b c.
Proof.
  intro H. pose (rho := enc_values M [a;b;c]).
  apply (proj2 (eas_fork_values_denote rho (Var 0) (Var 1) (Var 2) a b c
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))) in H.
  destruct (eaw_fork_decreases M classic HM rho (Var 0) (Var 1) (Var 2) a b c
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) H) as [Ha Hb].
  split; [destruct (ean_order_total M classic HM a c)|destruct (ean_order_total M classic HM b c)]; tauto.
Qed.

End NativeForkPrefix.
Print Assumptions eas_fork_values_denote.
Print Assumptions eas_literal_true_prefix.
Print Assumptions eas_fork_fixed_prefix.
