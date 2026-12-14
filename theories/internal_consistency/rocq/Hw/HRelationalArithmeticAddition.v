(** Native full-NAT addition laws in arbitrary relational H models.
    Every semantic law record is instantiated by the existing proved
    native supplier; no arithmetic premise is added to the model. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  HRelationalSemantics HRelationalCover HRelationalNaturalClosure HRelationalArithmetic
  HSetoidSemantics HSetoidFacts HFullNatGraphs HFullNatGraphLaws HNativeFullNat
  HNativeFullNatSuppliers HFullNatAdditionAlgebra HFullNatAdditionDomain.
Unset Implicit Arguments.

Section Addition.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : hr_model M).
Let A := hr_algebra M HM.
Let Cover := hrc_structure M.
Let HC := hrc_model M classic HM.
Let cert := hn_full_nat_add_laws classic.
Let obj := hrc_const M.
Let val a : hrc_value M (obj a) a := er_eq_refl M A a.
Let add_cover a b c := hra_cover_add M HM (obj a) (obj b) (obj c) a b c (val a) (val b) (val c).
Let nat_cover a := hra_cover_natural M classic HM (obj a) a (val a).
Let empty_cover a := hra_cover_empty M HM (obj a) a (val a).
Let succ_cover a b := hra_cover_successor M classic HM (obj a) (obj b) a b (val a) (val b).
Let eq_cover a b := hra_cover_equal M HM (obj a) (obj b) a b (val a) (val b).
Let mem_cover a b := hra_cover_member M HM (obj a) (obj b) a b (val a) (val b).

Theorem hra_add_naturals a b c : hra_add M a b c ->
  hrn_natural M a /\ hrn_natural M b /\ hrn_natural M c.
Proof.
  intro H. destruct (hfg_add_naturals Cover classic HC (obj a) (obj b) (obj c)
    (proj2 (add_cover a b c) H)) as [Ha [Hb Hc]].
  exact (conj (proj1 (nat_cover a) Ha) (conj (proj1 (nat_cover b) Hb) (proj1 (nat_cover c) Hc))).
Qed.

Theorem hra_add_zero a z c : hrn_natural M a -> hra_empty M z ->
  (hra_add M a z c <-> er_equality M c a).
Proof.
  intros Ha Hz. exact (iff_trans (iff_sym (add_cover a z c))
    (iff_trans (hnf_add_zero Cover classic HC (obj a) (obj z) (obj c)
      (proj2 (nat_cover a) Ha) (proj2 (empty_cover z) Hz)) (eq_cover c a))).
Qed.

Theorem hra_add_successor a b sb c : hra_successor M b sb ->
  (hra_add M a sb c <-> exists r, hra_add M a b r /\ hra_successor M r c).
Proof.
  intro Hbs. eapply iff_trans; [exact (iff_sym (add_cover a sb c))|].
  eapply iff_trans; [exact (hnf_add_successor Cover classic HC (obj a) (obj b) (obj sb) (obj c)
    (proj2 (succ_cover b sb) Hbs))|].
  split.
  - intros [o [Hadd Hsucc]]. destruct (hrc_value_total M A o) as [r Hr]. exists r. split.
    + exact (proj1 (hra_cover_add M HM (obj a) (obj b) o a b r (val a) (val b) Hr) Hadd).
    + exact (proj1 (hra_cover_successor M classic HM o (obj c) r c Hr (val c)) Hsucc).
  - intros [r [Hadd Hsucc]]. exists (obj r). split.
    + exact (proj2 (add_cover a b r) Hadd).
    + exact (proj2 (succ_cover r c) Hsucc).
Qed.

Theorem hra_add_step a b sb c sc : hra_successor M b sb -> hra_add M a b c ->
  hra_successor M c sc -> hra_add M a sb sc.
Proof. intros Hb Hsum Hc. apply (proj2 (hra_add_successor a b sb sc Hb)). exists c. auto. Qed.

Theorem hra_add_bounds a b c : hra_add M a b c ->
  (er_order M a c \/ er_equality M a c) /\ (er_order M b c \/ er_equality M b c).
Proof.
  intro H. destruct (hfd_add_bounds Cover classic HC cert (obj a) (obj b) (obj c)
    (proj2 (add_cover a b c) H)) as [Ha Hb].
  split.
  - destruct Ha as [Ha|Ha]; [left; exact (proj1 (mem_cover a c) Ha)|right; exact (proj1 (eq_cover a c) Ha)].
  - destruct Hb as [Hb|Hb]; [left; exact (proj1 (mem_cover b c) Hb)|right; exact (proj1 (eq_cover b c) Hb)].
Qed.

Theorem hra_add_commutative a b c : hra_add M a b c <-> hra_add M b a c.
Proof.
  exact (iff_trans (iff_sym (add_cover a b c))
    (iff_trans (hfa_add_commutative Cover classic HC cert (obj a) (obj b) (obj c)) (add_cover b a c))).
Qed.

Theorem hra_add_functional a b c d : hra_add M a b c -> hra_add M a b d -> er_equality M c d.
Proof.
  intros Hc Hd. apply (proj1 (eq_cover c d)).
  exact (hfa_add_functional Cover classic HC cert (obj a) (obj b) (obj c) (obj d)
    (proj2 (add_cover a b c) Hc) (proj2 (add_cover a b d) Hd)).
Qed.

Theorem hra_add_right_cancel a b b' c : hra_add M a b c -> hra_add M a b' c -> er_equality M b b'.
Proof.
  intros Hb Hb'. apply (proj1 (eq_cover b b')).
  exact (hfd_add_right_cancel Cover classic HC cert (obj a) (obj b) (obj c) (obj b')
    (proj2 (add_cover a b c) Hb) (proj2 (add_cover a b' c) Hb')).
Qed.

Theorem hra_add_left_cancel a a' b c : hra_add M a b c -> hra_add M a' b c -> er_equality M a a'.
Proof.
  intros Ha Ha'. exact (hra_add_right_cancel b a a' c
    (proj1 (hra_add_commutative a b c) Ha) (proj1 (hra_add_commutative a' b c) Ha')).
Qed.

End Addition.
Print Assumptions hra_add_naturals.
Print Assumptions hra_add_zero.
Print Assumptions hra_add_successor.
Print Assumptions hra_add_step.
Print Assumptions hra_add_bounds.
Print Assumptions hra_add_functional.
Print Assumptions hra_add_left_cancel.
