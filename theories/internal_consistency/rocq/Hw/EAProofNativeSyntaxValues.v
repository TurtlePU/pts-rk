(** Value-level interfaces to the literal append and concatenation graphs.
    All values range over an arbitrary original EA model. *)
From Stdlib Require Import Lists.List Setoid Morphisms.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EARelationalValueHelpers EANativeOrder EANativeCodingSyntax
  EANativeEvalTactics EANativeTermAlgebra EANativeCodingAlgebra
  EAProofSyntaxV1 EAProofNativeWords EAProofNativeWordsFork EAProofNativeWordsAppend
  EAProofNativeSyntaxWords.
Import ListNotations.
Unset Implicit Arguments.

Definition eas_append_values M a b n c :=
  ~er_zero M a /\ eaw_length M b n /\ exists e p s,
    er_exponent M n e /\ er_multiplication M a e p /\
    er_addition M c e s /\ er_addition M p b s.
Definition eas_concat_values M a b c := exists n, eas_append_values M a b n c.

Section NativeSyntaxValues.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eas_append_values_denote rho ta tb tn tc a b n c :
  er_term_denote M rho ta a -> er_term_denote M rho tb b ->
  er_term_denote M rho tn n -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_append_formula ta tb tn tc) <-> eas_append_values M a b n c).
Proof.
  intros Ha Hb Hn Hc. rewrite (eaw_append_exposed M classic HM),
    (eaw_length_denote M classic HM rho tb tn b n Hb Hn).
  unfold ent_equal. rewrite (enc_eq_value M A rho ta zero a Ha).
  change ((~er_zero M a) /\ eaw_length M b n /\
    er_formula_denote M rho (Eq (add tc (exp2 tn)) (add (mul ta (exp2 tn)) tb)) <-> eas_append_values M a b n c).
  unfold eas_append_values. split.
  - intros [Hnz [Hlen E]].
    destruct (er_unary_total M A 1 n) as [e He], (er_binary_total M A 1 a e) as [p Hp],
      (er_binary_total M A 0 c e) as [s Hs].
    rewrite (enc_eq_value M A rho (add tc (exp2 tn)) (add (mul ta (exp2 tn)) tb) s
      ltac:(enc_eval A)) in E.
    apply (proj1 (erv_binary M A rho 0 (mul ta (exp2 tn)) tb p b s ltac:(enc_eval A) Hb)) in E.
    split; [exact Hnz|]. split; [exact Hlen|]. exists e,p,s. auto.
  - intros [Hnz [Hlen [e [p [s [He [Hp [Hs E]]]]]]]].
    split; [exact Hnz|]. split; [exact Hlen|].
    apply (proj2 (enc_eq_value M A rho (add tc (exp2 tn)) (add (mul ta (exp2 tn)) tb) s
      ltac:(enc_eval A))). enc_eval A.
Qed.

Theorem eas_concat_values_denote rho ta tb tc a b c :
  er_term_denote M rho ta a -> er_term_denote M rho tb b -> er_term_denote M rho tc c ->
  (er_formula_denote M rho (eap_concat_formula ta tb tc) <-> eas_concat_values M a b c).
Proof.
  intros Ha Hb Hc. unfold eap_concat_formula.
  rewrite (enc_bounded_exists_denote M classic A rho tb _ b Hb).
  assert (E : forall n, er_formula_denote M (er_extend M n rho)
    (eap_append_formula (ren_term S ta) (ren_term S tb) (Var 0) (ren_term S tc)) <->
    eas_append_values M a b n c).
  { intro n. apply eas_append_values_denote; enc_eval A. }
  setoid_rewrite E. unfold eas_concat_values. split.
  - intros [n [_ H]]. now exists n.
  - intros [n H]. exists n. split; [exact (eaw_length_bound M classic HM b n (proj1 (proj2 H)))|exact H].
Qed.

Theorem eas_append_values_length a b na nb c s :
  eaw_length M a na -> eas_append_values M a b nb c -> er_addition M na nb s -> eaw_length M c s.
Proof.
  intros Hna Happ Hs. pose (rho := enc_values M [a;b;na;nb;c;s]).
  apply (proj1 (eaw_length_denote M classic HM rho (Var 4) (add (Var 2) (Var 3)) c s
    ltac:(enc_eval A) ltac:(enc_eval A))).
  apply (eas_append_length M classic HM rho (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)).
  - apply (proj2 (eaw_length_denote M classic HM rho (Var 0) (Var 2) a na
      ltac:(enc_eval A) ltac:(enc_eval A))). exact Hna.
  - apply (proj2 (eas_append_values_denote rho (Var 0) (Var 1) (Var 3) (Var 4) a b nb c
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))). exact Happ.
Qed.

Theorem eas_concat_left_cancel a b b' c : eas_concat_values M a b c -> eas_concat_values M a b' c ->
  er_equality M b b'.
Proof.
  intros [n H] [n' H']. destruct (eaw_length_total M classic HM a (proj1 H)) as [na [_ Hna]].
  pose (rho := enc_values M [a;b;b';na;n;n';c]).
  apply (proj1 (er_eq_values M A rho (Var 1) (Var 2) b b' ltac:(enc_eval A) ltac:(enc_eval A))).
  assert (E : ent_equal M A rho (Var 4) (Var 5) /\ ent_equal M A rho (Var 1) (Var 2)).
  { apply (eas_append_left_cancel M classic HM rho (Var 0) (Var 1) (Var 2) (Var 3)
      (Var 4) (Var 5) (Var 6)).
    - apply (proj2 (eaw_length_denote M classic HM rho (Var 0) (Var 3) a na
      ltac:(enc_eval A) ltac:(enc_eval A))). exact Hna.
    - apply (proj2 (eas_append_values_denote rho (Var 0) (Var 1) (Var 4) (Var 6) a b n c
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))). exact H.
    - apply (proj2 (eas_append_values_denote rho (Var 0) (Var 2) (Var 5) (Var 6) a b' n' c
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))). exact H'. }
  exact (proj2 E).
Qed.

Theorem eas_append_values_proper a b n c a' b' n' c' :
  er_equality M a a' -> er_equality M b b' -> er_equality M n n' -> er_equality M c c' ->
  (eas_append_values M a b n c <-> eas_append_values M a' b' n' c').
Proof.
  intros Ea Eb En Ec. pose (rho := enc_values M [a;b;n;c]). pose (tau := enc_values M [a';b';n';c']).
  rewrite <- (eas_append_values_denote rho (Var 0) (Var 1) (Var 2) (Var 3) a b n c
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (eas_append_values_denote tau (Var 0) (Var 1) (Var 2) (Var 3) a' b' n' c'
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply er_formula_valuation_proper; [exact A|]. intros [|[|[|[|i]]]];
    assumption || apply er_eq_refl, A.
Qed.
Theorem eas_concat_values_proper a b c a' b' c' :
  er_equality M a a' -> er_equality M b b' -> er_equality M c c' ->
  (eas_concat_values M a b c <-> eas_concat_values M a' b' c').
Proof.
  intros Ea Eb Ec. unfold eas_concat_values. split; intros [n H]; exists n.
  - apply (proj1 (eas_append_values_proper a b n c a' b' n c' Ea Eb (er_eq_refl M A n) Ec)), H.
  - apply (proj2 (eas_append_values_proper a b n c a' b' n c' Ea Eb (er_eq_refl M A n) Ec)), H.
Qed.

Theorem eas_concat_output_unique a b c d : eas_concat_values M a b c -> eas_concat_values M a b d ->
  er_equality M c d.
Proof.
  intros [n H] [n' H']. pose proof (eaw_length_unique M classic HM b n' n
    (proj1 (proj2 H')) (proj1 (proj2 H))) as En.
  apply (proj1 (eas_append_values_proper a b n' d a b n d
    (er_eq_refl M A a) (er_eq_refl M A b) En (er_eq_refl M A d))) in H'.
  pose (rho := enc_values M [a;b;n;c;d]).
  apply (proj1 (er_eq_values M A rho (Var 3) (Var 4) c d ltac:(enc_eval A) ltac:(enc_eval A))).
  apply (eaw_append_output_unique M classic HM rho (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)).
  - apply (proj2 (eas_append_values_denote rho (Var 0) (Var 1) (Var 2) (Var 3) a b n c
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), H.
  - apply (proj2 (eas_append_values_denote rho (Var 0) (Var 1) (Var 2) (Var 4) a b n d
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), H'.
Qed.

Theorem eas_concat_right_cancel a a' b c : eas_concat_values M a b c -> eas_concat_values M a' b c ->
  er_equality M a a'.
Proof.
  intros [n H] [n' H']. pose proof (eaw_length_unique M classic HM b n' n
    (proj1 (proj2 H')) (proj1 (proj2 H))) as En.
  apply (proj1 (eas_append_values_proper a' b n' c a' b n c
    (er_eq_refl M A a') (er_eq_refl M A b) En (er_eq_refl M A c))) in H'.
  pose (rho := enc_values M [a;a';b;n;c]).
  apply (proj1 (er_eq_values M A rho (Var 0) (Var 1) a a' ltac:(enc_eval A) ltac:(enc_eval A))).
  assert (Hleft : er_formula_denote M rho (eap_append_formula (Var 0) (Var 2) (Var 3) (Var 4))).
  { apply (proj2 (eas_append_values_denote rho (Var 0) (Var 2) (Var 3) (Var 4) a b n c
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), H. }
  assert (Hright : er_formula_denote M rho (eap_append_formula (Var 1) (Var 2) (Var 3) (Var 4))).
  { apply (proj2 (eas_append_values_denote rho (Var 1) (Var 2) (Var 3) (Var 4) a' b n c
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), H'. }
  exact (proj1 (eaw_append_split_unique M classic HM rho (Var 0) (Var 2) (Var 1) (Var 2) (Var 3) (Var 4) Hleft Hright)).
Qed.

End NativeSyntaxValues.
Print Assumptions eas_append_values_denote.
Print Assumptions eas_concat_values_denote.
Print Assumptions eas_append_values_length.
Print Assumptions eas_concat_left_cancel.
Print Assumptions eas_concat_values_proper.
Print Assumptions eas_concat_output_unique.
Print Assumptions eas_concat_right_cancel.
