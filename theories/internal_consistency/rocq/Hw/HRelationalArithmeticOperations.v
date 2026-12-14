(** Multiplication and exponentiation in the exact relational H interpretation.
    Existential cover objects are evaluated back into the original carrier;
    all arithmetic laws are supplied by the proved native full-NAT theorems. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  HRelationalSemantics HRelationalCover HRelationalNaturalClosure HRelationalArithmetic
  HRelationalArithmeticAddition HSetoidSemantics HSetoidFacts HStandardNumerals
  HFullNatGraphs HFullNatGraphLaws HNativeFullNat HNativeFullNatMultiplication
  HNativeFullNatExponentiation HNativeFullNatSuppliers HFullNatAdditionAlgebra
  HFullNatFunctionality HFullNatMultiplicationLaws HFullNatExponentLaws.
Unset Implicit Arguments.

Definition hra_le M a b := er_order M a b \/ er_equality M a b.

Section Operations.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : hr_model M).
Let A := hr_algebra M HM.
Let Cover := hrc_structure M.
Let HC := hrc_model M classic HM.
Let add_cert := hn_full_nat_add_laws classic.
Let mul_cert := hn_full_nat_mul_laws classic.
Let exp_cert := hn_full_nat_exp_laws classic.
Let obj := hrc_const M.
Let val a : hrc_value M (obj a) a := er_eq_refl M A a.
Let add_cover a b c := hra_cover_add M HM (obj a) (obj b) (obj c) a b c (val a) (val b) (val c).
Let mul_cover a b c := hra_cover_mul M HM (obj a) (obj b) (obj c) a b c (val a) (val b) (val c).
Let exp_cover a b := hra_cover_exp M HM (obj a) (obj b) a b (val a) (val b).
Let one_cover a := hra_cover_one M HM (obj a) a (val a).
Let nat_cover a := hra_cover_natural M classic HM (obj a) a (val a).
Let empty_cover a := hra_cover_empty M HM (obj a) a (val a).
Let succ_cover a b := hra_cover_successor M classic HM (obj a) (obj b) a b (val a) (val b).
Let eq_cover a b := hra_cover_equal M HM (obj a) (obj b) a b (val a) (val b).

Theorem hra_cover_le o u a b : hrc_value M o a -> hrc_value M u b ->
  (hfa_le Cover o u <-> hra_le M a b).
Proof.
  intros Ho Hu. unfold hfa_le, hra_le. split; intros [H|H].
  - left. exact (proj1 (hra_cover_member M HM o u a b Ho Hu) H).
  - right. exact (proj1 (hra_cover_equal M HM o u a b Ho Hu) H).
  - left. exact (proj2 (hra_cover_member M HM o u a b Ho Hu) H).
  - right. exact (proj2 (hra_cover_equal M HM o u a b Ho Hu) H).
Qed.
Let le_cover a b := hra_cover_le (obj a) (obj b) a b (val a) (val b).

Theorem hra_one_natural a : hra_one M a -> hrn_natural M a.
Proof.
  intro H. exact (proj1 (nat_cover a)
    (hnf_one_natural Cover classic HC (obj a) (proj2 (one_cover a) H))).
Qed.

Theorem hra_one_successor a : hra_one M a <-> exists z, hra_empty M z /\ hra_successor M z a.
Proof.
  eapply iff_trans; [exact (iff_sym (one_cover a))|].
  eapply iff_trans; [exact (hfg_one_adequate Cover classic (obj a))|].
  change ((exists o, hss_empty Cover o /\ hss_successor Cover o (obj a)) <->
    exists z, hra_empty M z /\ hra_successor M z a).
  split.
  - intros [o [Ho Hsucc]]. destruct (hrc_value_total M A o) as [z Hz]. exists z. split.
    + exact (proj1 (hra_cover_empty M HM o z Hz) Ho).
    + exact (proj1 (hra_cover_successor M classic HM o (obj a) z a Hz (val a)) Hsucc).
  - intros [z [Hz Hsucc]]. exists (obj z). split;
      [exact (proj2 (empty_cover z) Hz)|exact (proj2 (succ_cover z a) Hsucc)].
Qed.

Theorem hra_mul_naturals a b c : hra_mul M a b c ->
  hrn_natural M a /\ hrn_natural M b /\ hrn_natural M c.
Proof.
  intro H. destruct (hfg_mul_naturals Cover classic HC (obj a) (obj b) (obj c)
    (proj2 (mul_cover a b c) H)) as [Ha [Hb Hc]].
  exact (conj (proj1 (nat_cover a) Ha) (conj (proj1 (nat_cover b) Hb) (proj1 (nat_cover c) Hc))).
Qed.

Theorem hra_exp_naturals a b : hra_exp M a b -> hrn_natural M a /\ hrn_natural M b.
Proof.
  intro H. destruct (hfg_exp_naturals Cover classic HC (obj a) (obj b)
    (proj2 (exp_cover a b) H)) as [Ha Hb].
  exact (conj (proj1 (nat_cover a) Ha) (proj1 (nat_cover b) Hb)).
Qed.

Theorem hra_mul_zero a z c : hrn_natural M a -> hra_empty M z ->
  (hra_mul M a z c <-> hra_empty M c).
Proof.
  intros Ha Hz. exact (iff_trans (iff_sym (mul_cover a z c))
    (iff_trans (hnf_mul_zero Cover classic HC (obj a) (obj z) (obj c)
      (proj2 (nat_cover a) Ha) (proj2 (empty_cover z) Hz)) (empty_cover c))).
Qed.

Theorem hra_mul_left_zero z b c : hra_empty M z -> hrn_natural M b ->
  (hra_mul M z b c <-> hra_empty M c).
Proof.
  intros Hz Hb. exact (iff_trans (iff_sym (mul_cover z b c))
    (iff_trans (hnf_mul_left_zero Cover classic HC (obj z) (obj b) (obj c)
      (proj2 (empty_cover z) Hz) (proj2 (nat_cover b) Hb)) (empty_cover c))).
Qed.

Theorem hra_mul_successor a b sb c : hra_successor M b sb ->
  (hra_mul M a sb c <-> exists r, hra_mul M a b r /\ hra_add M r a c).
Proof.
  intro Hbs. eapply iff_trans; [exact (iff_sym (mul_cover a sb c))|].
  eapply iff_trans; [exact (hnf_mul_successor Cover classic HC (obj a) (obj b) (obj sb) (obj c)
    (proj2 (succ_cover b sb) Hbs))|].
  split.
  - intros [o [Hmul Hadd]]. destruct (hrc_value_total M A o) as [r Hr]. exists r. split.
    + exact (proj1 (hra_cover_mul M HM (obj a) (obj b) o a b r (val a) (val b) Hr) Hmul).
    + exact (proj1 (hra_cover_add M HM o (obj a) (obj c) r a c Hr (val a) (val c)) Hadd).
  - intros [r [Hmul Hadd]]. exists (obj r). split;
      [exact (proj2 (mul_cover a b r) Hmul)|exact (proj2 (add_cover r a c) Hadd)].
Qed.

Theorem hra_mul_step a b sb r c : hra_successor M b sb -> hra_mul M a b r ->
  hra_add M r a c -> hra_mul M a sb c.
Proof. intros Hb Hmul Hadd. apply (proj2 (hra_mul_successor a b sb c Hb)). exists r. auto. Qed.

Theorem hra_exp_zero z c : hra_empty M z -> (hra_exp M z c <-> hra_one M c).
Proof.
  intro Hz. exact (iff_trans (iff_sym (exp_cover z c))
    (iff_trans (hnf_exp_zero Cover classic HC (obj z) (obj c)
      (proj2 (empty_cover z) Hz)) (one_cover c))).
Qed.

Theorem hra_exp_successor b sb c : hra_successor M b sb ->
  (hra_exp M sb c <-> exists r, hra_exp M b r /\ hra_add M r r c).
Proof.
  intro Hbs. eapply iff_trans; [exact (iff_sym (exp_cover sb c))|].
  eapply iff_trans; [exact (hnf_exp_successor Cover classic HC (obj b) (obj sb) (obj c)
    (proj2 (succ_cover b sb) Hbs))|].
  split.
  - intros [o [Hexp Hadd]]. destruct (hrc_value_total M A o) as [r Hr]. exists r. split.
    + exact (proj1 (hra_cover_exp M HM (obj b) o b r (val b) Hr) Hexp).
    + exact (proj1 (hra_cover_add M HM o o (obj c) r r c Hr Hr (val c)) Hadd).
  - intros [r [Hexp Hadd]]. exists (obj r). split;
      [exact (proj2 (exp_cover b r) Hexp)|exact (proj2 (add_cover r r c) Hadd)].
Qed.

Theorem hra_exp_step b sb r c : hra_successor M b sb -> hra_exp M b r ->
  hra_add M r r c -> hra_exp M sb c.
Proof. intros Hb Hexp Hadd. apply (proj2 (hra_exp_successor b sb c Hb)). exists r. auto. Qed.

Theorem hra_mul_functional a b c d : hra_mul M a b c -> hra_mul M a b d -> er_equality M c d.
Proof.
  intros Hc Hd. apply (proj1 (eq_cover c d)).
  exact (hfm_mul_functional Cover classic HC add_cert mul_cert (obj a) (obj b) (obj c) (obj d)
    (proj2 (mul_cover a b c) Hc) (proj2 (mul_cover a b d) Hd)).
Qed.

Theorem hra_exp_functional a b c : hra_exp M a b -> hra_exp M a c -> er_equality M b c.
Proof.
  intros Hb Hc. apply (proj1 (eq_cover b c)).
  exact (hfm_exp_functional Cover classic HC add_cert exp_cert (obj a) (obj b) (obj c)
    (proj2 (exp_cover a b) Hb) (proj2 (exp_cover a c) Hc)).
Qed.

Theorem hra_mul_commutative a b c : hra_mul M a b c <-> hra_mul M b a c.
Proof.
  exact (iff_trans (iff_sym (mul_cover a b c))
    (iff_trans (hfm_mul_commutative Cover classic HC add_cert mul_cert (obj a) (obj b) (obj c))
      (mul_cover b a c))).
Qed.

Theorem hra_mul_nonzero_bound a b c : hra_mul M a b c -> ~hra_empty M b -> hra_le M a c.
Proof.
  intros Hmul Hb. apply (proj1 (le_cover a c)).
  apply (hfm_mul_nonzero_bound Cover classic HC add_cert mul_cert (obj a) (obj b) (obj c)
    (proj2 (mul_cover a b c) Hmul)). intro H. exact (Hb (proj1 (empty_cover b) H)).
Qed.

Theorem hra_mul_bounds a b c : hra_mul M a b c -> ~hra_empty M a -> ~hra_empty M b ->
  hra_le M a c /\ hra_le M b c.
Proof.
  intros Hmul Ha Hb. split; [exact (hra_mul_nonzero_bound a b c Hmul Hb)|].
  exact (hra_mul_nonzero_bound b a c (proj1 (hra_mul_commutative a b c) Hmul) Ha).
Qed.

Theorem hra_mul_right_decreasing a b c j : hra_mul M a b c -> hra_le M j b ->
  exists v, hra_le M v c /\ hra_mul M a j v.
Proof.
  intros Hmul Hj. destruct (hfm_mul_right_decreasing Cover classic HC add_cert mul_cert
    (obj a) (obj b) (obj c) (obj j) (proj2 (mul_cover a b c) Hmul) (proj2 (le_cover j b) Hj))
    as [o [Hle Hpart]]. destruct (hrc_value_total M A o) as [v Hv]. exists v. split.
  - exact (proj1 (hra_cover_le o (obj c) v c Hv (val c)) Hle).
  - exact (proj1 (hra_cover_mul M HM (obj a) (obj j) o a j v (val a) (val j) Hv) Hpart).
Qed.

Theorem hra_mul_decreasing a b c a' b' : hra_mul M a b c -> hra_le M a' a -> hra_le M b' b ->
  exists c', hra_le M c' c /\ hra_mul M a' b' c'.
Proof.
  intros Hmul Ha Hb. destruct (hfm_mul_decreasing Cover classic HC add_cert mul_cert
    (obj a) (obj b) (obj c) (obj a') (obj b') (proj2 (mul_cover a b c) Hmul)
    (proj2 (le_cover a' a) Ha) (proj2 (le_cover b' b) Hb)) as [o [Hle Hpart]].
  destruct (hrc_value_total M A o) as [c' Hc']. exists c'. split.
  - exact (proj1 (hra_cover_le o (obj c) c' c Hc' (val c)) Hle).
  - exact (proj1 (hra_cover_mul M HM (obj a') (obj b') o a' b' c' (val a') (val b') Hc') Hpart).
Qed.

Theorem hra_exp_index_successor a sa b : hra_successor M a sa -> hra_exp M a b -> hra_le M sa b.
Proof.
  intros Hsucc Hexp. apply (proj1 (le_cover sa b)).
  exact (hfm_exp_index_successor Cover classic HC add_cert exp_cert (obj a) (obj sa) (obj b)
    (proj2 (succ_cover a sa) Hsucc) (proj2 (exp_cover a b) Hexp)).
Qed.

End Operations.
Print Assumptions hra_one_successor.
Print Assumptions hra_mul_zero.
Print Assumptions hra_mul_successor.
Print Assumptions hra_exp_zero.
Print Assumptions hra_exp_successor.
Print Assumptions hra_mul_functional.
Print Assumptions hra_exp_functional.
Print Assumptions hra_mul_bounds.
Print Assumptions hra_mul_right_decreasing.
Print Assumptions hra_exp_index_successor.
