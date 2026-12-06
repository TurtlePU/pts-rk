(** Literal finite words obey the same native concatenation graph. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Lia Setoid Morphisms.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EANativeTermAlgebra EANativeTermOrder EANativeCodingAlgebra
  EAProofSyntaxV1 EAProofSyntaxAtoms EAProofSyntaxPatterns
  EAProofNativeWords EAProofNativeWordsFork EAProofNativeSyntaxWords
  EAProofNativeSyntaxValues EAProofNativeAtomsSmall.
Unset Implicit Arguments.

Section NativeLiteral.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eas_literal_word_nonzero rho bs : ~ent_equal M A rho (eap_literal (word_code bs)) zero.
Proof.
  setoid_rewrite (eas_literal_small M HM rho).
  change (~ent_equal M A rho (eap_small (N.to_nat (word_code bs))) (eap_small 0)).
  intro E. apply (proj1 (eas_small_equal M HM rho _ _)) in E.
  pose proof (bits_code_bounds bs). change (Pos.to_nat (bits_code bs) = 0%nat) in E. lia.
Qed.

Theorem eas_literal_append rho left right : er_formula_denote M rho
  (eap_append_formula (eap_literal (word_code left)) (eap_literal (word_code right))
    (eap_small (length right)) (eap_literal (word_code (left++right)))).
Proof.
  apply (eaw_append_exposed M classic HM). split; [apply eas_literal_word_nonzero|].
  split; [apply eas_literal_word_length; assumption|].
  setoid_rewrite (eas_literal_small M HM rho).
  setoid_rewrite (eas_small_exp M HM rho).
  setoid_rewrite (eas_small_mul M HM rho).
  setoid_rewrite (eas_small_add M HM rho).
  apply (proj2 (eas_small_equal M HM rho _ _)).
  pose proof (f_equal N.to_nat (eap_word_code_append left right)) as E.
  unfold pow2 in E. rewrite !N2Nat.inj_add, !N2Nat.inj_mul, N2Nat.inj_pow, Nat2N.id in E. exact E.
Qed.

Theorem eas_literal_concat_values rho left right a b c :
  er_term_denote M rho (eap_literal (word_code left)) a ->
  er_term_denote M rho (eap_literal (word_code right)) b ->
  er_term_denote M rho (eap_literal (word_code (left++right))) c ->
  eas_concat_values M a b c.
Proof.
  intros Ha Hb Hc. destruct (er_term_total M A rho (eap_small (length right))) as [n Hn]. exists n.
  apply (proj1 (eas_append_values_denote M classic HM rho
    (eap_literal (word_code left)) (eap_literal (word_code right)) (eap_small (length right))
    (eap_literal (word_code (left++right))) a b n c Ha Hb Hn Hc)).
  apply eas_literal_append.
Qed.

Lemma eas_literal_length_value rho bs a n :
  er_term_denote M rho (eap_literal (word_code bs)) a ->
  er_term_denote M rho (eap_small (length bs)) n -> eaw_length M a n.
Proof.
  intros Ha Hn. apply (proj1 (eaw_length_denote M classic HM rho
    (eap_literal (word_code bs)) (eap_small (length bs)) a n Ha Hn)).
  apply eas_literal_word_length; assumption.
Qed.

End NativeLiteral.
Print Assumptions eas_literal_append.
Print Assumptions eas_literal_concat_values.
