(** Standard finite literals inside arbitrary original EA models.  These
    metatheoretic inductions only describe fixed literal prefixes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith PArith.PArith Lia Setoid Morphisms.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeTermAlgebra EANativeTermOrder
  EANativeAddition EANativeMultiplication EANativeExponent EANativeCodingAlgebra
  EAProofSyntaxV1 EAProofSyntaxAtoms EAProofSyntaxPatterns
  EAProofNativeWordsFork EAProofNativeSyntaxWords.
Unset Implicit Arguments.

Section NativeSmall.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eas_small_add rho m n : ent_equal M A rho
  (add (eap_small m) (eap_small n)) (eap_small (m+n)).
Proof.
  induction n; [rewrite Nat.add_0_r; apply ent_add_zero; exact HM|].
  rewrite Nat.add_succ_r. cbn [eap_small].
  setoid_rewrite (ent_add_successor M HM rho). now setoid_rewrite IHn.
Qed.
Lemma eas_small_mul rho m n : ent_equal M A rho
  (mul (eap_small m) (eap_small n)) (eap_small (m*n)).
Proof.
  induction n; [rewrite Nat.mul_0_r; apply ent_mul_zero; exact HM|].
  rewrite Nat.mul_succ_r. cbn [eap_small].
  setoid_rewrite (ent_mul_successor M HM rho). setoid_rewrite IHn. apply eas_small_add.
Qed.
Lemma eas_small_exp rho n : ent_equal M A rho (exp2 (eap_small n)) (eap_small (2^n)).
Proof.
  induction n; [apply ent_exp_zero; exact HM|]. cbn [eap_small].
  setoid_rewrite (ent_exp_successor M HM rho). setoid_rewrite IHn.
  replace (2^S n)%nat with ((2^n)+(2^n))%nat by (rewrite Nat.pow_succ_r; lia).
  apply eas_small_add.
Qed.
Lemma eas_successor_not_zero rho t : ~ent_equal M A rho (succ t) zero.
Proof. exact (er_base_instances M A (er_model_base M HM) 1 t zero _ eq_refl rho). Qed.

Theorem eas_small_equal rho m n : ent_equal M A rho (eap_small m) (eap_small n) <-> m=n.
Proof.
  revert n. induction m; intros [|n]; cbn [eap_small].
  - split; [reflexivity|intros; reflexivity].
  - split; [intro E; exfalso; apply (eas_successor_not_zero rho (eap_small n)); now symmetry|discriminate].
  - split; [intro E; exfalso; exact (eas_successor_not_zero rho (eap_small m) E)|discriminate].
  - split.
    + intro E. apply ent_successor_injective in E. apply IHm in E. now subst.
    + intro E. injection E as E. subst. reflexivity.
Qed.
Theorem eas_small_order rho m n : ent_order M A rho (eap_small m) (eap_small n) <-> (m<=n)%nat.
Proof.
  revert n. induction m; intros [|n]; cbn [eap_small].
  - split; [lia|intro; apply ent_order_reflexive; assumption].
  - split; [lia|intro; apply ent_zero_le; assumption].
  - split; [intro H; exfalso|lia].
    exact (eas_successor_not_zero rho (eap_small m)
      (proj1 (ent_order_zero M classic HM rho (succ (eap_small m))) H)).
  - split.
    + intro H. apply (proj1 (ent_successor_order M classic HM rho (eap_small m) (eap_small n))) in H.
      apply IHm in H. lia.
    + intro H. apply (proj2 (ent_successor_order M classic HM rho (eap_small m) (eap_small n))), IHm. lia.
Qed.

Lemma eas_positive_literal_small rho p : ent_equal M A rho
  (eap_positive_literal p) (eap_small (Pos.to_nat p)).
Proof.
  induction p; cbn [eap_positive_literal].
  - rewrite Pos2Nat.inj_xI. setoid_rewrite IHp.
    change (ent_equal M A rho (succ (mul (eap_small 2) (eap_small (Pos.to_nat p))))
      (eap_small (S (2*Pos.to_nat p)))).
    setoid_rewrite eas_small_mul. reflexivity.
  - rewrite Pos2Nat.inj_xO. setoid_rewrite IHp.
    change (ent_equal M A rho (mul (eap_small 2) (eap_small (Pos.to_nat p)))
      (eap_small (2*Pos.to_nat p))). apply eas_small_mul.
  - reflexivity.
Qed.
Theorem eas_literal_small rho n : ent_equal M A rho (eap_literal n) (eap_small (N.to_nat n)).
Proof. destruct n; [reflexivity|apply eas_positive_literal_small]. Qed.

Theorem eas_literal_word_length rho bs : er_formula_denote M rho
  (eap_word_length_formula (eap_literal (word_code bs)) (eap_small (length bs))).
Proof.
  apply (eas_length_exposed M classic HM). setoid_rewrite eas_literal_small.
  change (ent_order M A rho (exp2 (eap_small (length bs))) (eap_small (N.to_nat (word_code bs))) /\
    ~ent_order M A rho (exp2 (eap_small (S (length bs)))) (eap_small (N.to_nat (word_code bs)))).
  setoid_rewrite eas_small_exp. rewrite !eas_small_order.
  pose proof (bits_code_bounds bs). change (2 ^ length bs <= Pos.to_nat (bits_code bs) /\
    ~2 ^ S (length bs) <= Pos.to_nat (bits_code bs))%nat. lia.
Qed.

End NativeSmall.
Print Assumptions eas_small_equal.
Print Assumptions eas_small_order.
Print Assumptions eas_literal_word_length.
