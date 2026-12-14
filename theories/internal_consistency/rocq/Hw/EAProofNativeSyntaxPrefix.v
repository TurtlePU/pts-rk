(** Fixed finite prefixes are parsed uniquely even when the suffix words
    are nonstandard carrier values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Setoid Morphisms.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EANativeTermAlgebra EANativeAdditionOrder
  EAProofSyntaxV1 EAProofSyntaxAtoms EAProofSyntaxPatterns
  EAProofNativeWords EAProofNativeWordsFork EAProofNativeWordsAppend
  EAProofNativeSyntaxWords EAProofNativeSyntaxValues EAProofNativeSyntaxConcat
  EAProofNativeAtomsSmall EAProofNativeSyntaxLiteral.
Import ListNotations.
Unset Implicit Arguments.

Definition eas_prefix M rho bits suffix output := exists prefix,
  er_term_denote M rho (eap_literal (word_code bits)) prefix /\
  eas_concat_values M prefix suffix output.

Section NativePrefix.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eas_append_equal_prefix_length rho a a' b b' na n n' c :
  er_formula_denote M rho (eap_word_length_formula a na) ->
  er_formula_denote M rho (eap_word_length_formula a' na) ->
  er_formula_denote M rho (eap_append_formula a b n c) ->
  er_formula_denote M rho (eap_append_formula a' b' n' c) ->
  ent_equal M A rho a a' /\ ent_equal M A rho b b'.
Proof.
  intros Hla Hla' H H'.
  pose proof (eas_length_term_unique M classic HM rho c (add na n) (add na n')
    (eas_append_length M classic HM rho a b na n c Hla H)
    (eas_append_length M classic HM rho a' b' na n' c Hla' H')) as E.
  apply (ent_add_cancel_left M classic HM rho na n n') in E.
  assert (Hsame : er_formula_denote M rho (eap_append_formula a' b' n c)).
  { apply (proj2 (eas_append_term_proper M classic HM rho a' b' n c a' b' n' c
      ltac:(reflexivity) ltac:(reflexivity) E ltac:(reflexivity))). exact H'. }
  exact (eaw_append_split_unique M classic HM rho a b a' b' n c H Hsame).
Qed.

Lemma eas_concat_equal_prefix_length a a' b b' na c :
  eaw_length M a na -> eaw_length M a' na ->
  eas_concat_values M a b c -> eas_concat_values M a' b' c ->
  er_equality M a a' /\ er_equality M b b'.
Proof.
  intros Hla Hla' [n H] [n' H']. pose (rho := enc_values M [a;a';b;b';na;n;n';c]).
  assert (E : ent_equal M A rho (Var 0) (Var 1) /\ ent_equal M A rho (Var 2) (Var 3)).
  { apply (eas_append_equal_prefix_length rho (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7)).
    - apply (proj2 (eaw_length_denote M classic HM rho (Var 0) (Var 4) a na
        ltac:(enc_eval A) ltac:(enc_eval A))), Hla.
    - apply (proj2 (eaw_length_denote M classic HM rho (Var 1) (Var 4) a' na
        ltac:(enc_eval A) ltac:(enc_eval A))), Hla'.
    - apply (proj2 (eas_append_values_denote M classic HM rho (Var 0) (Var 2) (Var 5) (Var 7) a b n c
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), H.
    - apply (proj2 (eas_append_values_denote M classic HM rho (Var 1) (Var 3) (Var 6) (Var 7) a' b' n' c
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), H'. }
  split.
  - apply (proj1 (er_eq_values M A rho (Var 0) (Var 1) a a' ltac:(enc_eval A) ltac:(enc_eval A))), (proj1 E).
  - apply (proj1 (er_eq_values M A rho (Var 2) (Var 3) b b' ltac:(enc_eval A) ltac:(enc_eval A))), (proj2 E).
Qed.

Lemma eas_prefix_given rho bits a b c : er_term_denote M rho (eap_literal (word_code bits)) a ->
  (eas_prefix M rho bits b c <-> eas_concat_values M a b c).
Proof.
  intro Ha. split.
  - intros [p [Hp H]]. apply (proj1 (eas_concat_values_proper M classic HM p b c a b c
      (er_term_unique M A rho _ p a Hp Ha) (er_eq_refl M A b) (er_eq_refl M A c))), H.
  - intro H. exists a. auto.
Qed.
Lemma eas_prefix_proper rho bits b c b' c' : er_equality M b b' -> er_equality M c c' ->
  (eas_prefix M rho bits b c <-> eas_prefix M rho bits b' c').
Proof.
  intros Eb Ec. destruct (er_term_total M A rho (eap_literal (word_code bits))) as [a Ha].
  rewrite (eas_prefix_given rho bits a b c Ha), (eas_prefix_given rho bits a b' c' Ha).
  exact (eas_concat_values_proper M classic HM a b c a b' c' (er_eq_refl M A a) Eb Ec).
Qed.
Lemma eas_prefix_cancel rho bits b c out : eas_prefix M rho bits b out -> eas_prefix M rho bits c out ->
  er_equality M b c.
Proof.
  destruct (er_term_total M A rho (eap_literal (word_code bits))) as [a Ha].
  rewrite !(eas_prefix_given rho bits a _ _ Ha). apply eas_concat_left_cancel; assumption.
Qed.

Lemma eas_concat_associate_iff a b c d f e : eas_concat_values M a b d -> eas_concat_values M b c f ->
  (eas_concat_values M d c e <-> eas_concat_values M a f e).
Proof.
  intros H1 H3. split.
  - intro H2. destruct (eas_concat_associate M classic HM a b c d e H1 H2) as [g [Hg H]].
    apply (proj1 (eas_concat_values_proper M classic HM a g e a f e
      (er_eq_refl M A a) (eas_concat_output_unique M classic HM b c g f Hg H3) (er_eq_refl M A e))), H.
  - intro H4. destruct H3 as [nc H3].
    destruct (eas_append_total M classic HM d c nc (eas_concat_nonzero M classic HM a b d H1)
      (proj1 (proj2 H3))) as [out Hout].
    assert (H2 : eas_concat_values M d c out) by (now exists nc).
    destruct (eas_concat_associate M classic HM a b c d out H1 H2) as [g [Hg H]].
    assert (Haf : eas_concat_values M a f out).
    { apply (proj1 (eas_concat_values_proper M classic HM a g out a f out
        (er_eq_refl M A a) (eas_concat_output_unique M classic HM b c g f Hg ltac:(now exists nc))
        (er_eq_refl M A out))), H. }
    apply (proj1 (eas_concat_values_proper M classic HM d c out d c e
      (er_eq_refl M A d) (er_eq_refl M A c) (eas_concat_output_unique M classic HM a f out e Haf H4))), H2.
Qed.

Theorem eas_prefix_cons rho bit bits b c : eas_prefix M rho (bit::bits) b c <->
  exists d, eas_prefix M rho bits b d /\ eas_prefix M rho [bit] d c.
Proof.
  destruct (er_term_total M A rho (eap_literal (word_code [bit]))) as [p Hp],
    (er_term_total M A rho (eap_literal (word_code bits))) as [q Hq],
    (er_term_total M A rho (eap_literal (word_code (bit::bits)))) as [r Hr].
  assert (Hcat : eas_concat_values M p q r).
  { exact (eas_literal_concat_values M classic HM rho [bit] bits p q r Hp Hq Hr). }
  rewrite (eas_prefix_given rho (bit::bits) r b c Hr). split.
  - intro H. destruct (eas_concat_associate M classic HM p q b r c Hcat H) as [d [Hd Hpd]].
    exists d. split; [now apply (eas_prefix_given rho bits q b d Hq)|
      now apply (eas_prefix_given rho [bit] p d c Hp)].
  - intros [d [Hd Hpd]]. apply (eas_prefix_given rho bits q b d Hq) in Hd.
    apply (eas_prefix_given rho [bit] p d c Hp) in Hpd.
    exact (proj2 (eas_concat_associate_iff p q b r d c Hcat Hd) Hpd).
Qed.

Theorem eas_prefix_bit_unique rho bit bit' b c out :
  eas_prefix M rho [bit] b out -> eas_prefix M rho [bit'] c out ->
  bit=bit' /\ er_equality M b c.
Proof.
  destruct (er_term_total M A rho (eap_literal (word_code [bit]))) as [p Hp],
    (er_term_total M A rho (eap_literal (word_code [bit']))) as [q Hq],
    (er_term_total M A rho (eap_small 1)) as [n Hn].
  rewrite (eas_prefix_given rho [bit] p b out Hp), (eas_prefix_given rho [bit'] q c out Hq).
  intros Hb Hc. destruct (eas_concat_equal_prefix_length p q b c n out
    (eas_literal_length_value M classic HM rho [bit] p n Hp Hn)
    (eas_literal_length_value M classic HM rho [bit'] q n Hq Hn) Hb Hc) as [Epq Ebc].
  split; [|exact Ebc].
  pose proof (proj2 (er_eq_values M A rho (eap_literal (word_code [bit]))
    (eap_literal (word_code [bit'])) p q Hp Hq) Epq) as E.
  change (ent_equal M A rho (eap_literal (word_code [bit])) (eap_literal (word_code [bit']))) in E.
  setoid_rewrite (eas_literal_small M HM rho) in E.
  apply (proj1 (eas_small_equal M HM rho _ _)) in E.
  destruct bit,bit'; reflexivity || discriminate E.
Qed.

Theorem eas_fixed_prefix_comparable rho left right b c out :
  eas_prefix M rho left b out -> eas_prefix M rho right c out ->
  (exists rest, right=left++rest) \/ (exists rest, left=right++rest).
Proof.
  revert right b c out. induction left as [|bit left IH]; intros [|bit' right] b c out Hleft Hright.
  - left. exists []. reflexivity.
  - left. exists (bit'::right). reflexivity.
  - right. exists (bit::left). reflexivity.
  - apply eas_prefix_cons in Hleft as [d [Hleft Hd]].
    apply eas_prefix_cons in Hright as [e [Hright He]].
    destruct (eas_prefix_bit_unique rho bit bit' d e out Hd He) as [Ebit Ede]. subst bit'.
    apply (proj2 (eas_prefix_proper rho right c d c e (er_eq_refl M A c) Ede)) in Hright.
    destruct (IH right b c d Hleft Hright) as [[rest E]|[rest E]];
      [left|right]; exists rest; cbn; now rewrite E.
Qed.

Theorem eas_fixed_tree_prefix_unique rho t u b c out :
  eas_prefix M rho (tree_bits t) b out -> eas_prefix M rho (tree_bits u) c out ->
  t=u /\ er_equality M b c.
Proof.
  intros Ht Hu. assert (E : t=u).
  { destruct (eas_fixed_prefix_comparable rho (tree_bits t) (tree_bits u) b c out Ht Hu)
      as [[rest H]|[rest H]].
    - exact (proj1 (tree_bits_prefix_free t u rest (eq_sym H))).
    - symmetry. exact (proj1 (tree_bits_prefix_free u t rest (eq_sym H))). }
  subst u. split; [reflexivity|]. exact (eas_prefix_cancel rho (tree_bits t) b c out Ht Hu).
Qed.

Theorem eas_fixed_fork_prefix_unique rho t u b c out :
  eas_prefix M rho (true::tree_bits t) b out -> eas_prefix M rho (true::tree_bits u) c out ->
  t=u /\ er_equality M b c.
Proof.
  rewrite !eas_prefix_cons. intros [d [Ht Hd]] [e [Hu He]].
  destruct (eas_prefix_bit_unique rho true true d e out Hd He) as [_ Ede].
  apply (proj2 (eas_prefix_proper rho (tree_bits u) c d c e (er_eq_refl M A c) Ede)) in Hu.
  exact (eas_fixed_tree_prefix_unique rho t u b c d Ht Hu).
Qed.

End NativePrefix.
Print Assumptions eas_prefix_cons.
Print Assumptions eas_prefix_bit_unique.
Print Assumptions eas_fixed_tree_prefix_unique.
Print Assumptions eas_fixed_fork_prefix_unique.
