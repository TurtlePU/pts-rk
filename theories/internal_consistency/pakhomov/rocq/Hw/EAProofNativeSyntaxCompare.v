(** Constructor comparison under a bounded common word extension.  Recursive
    parsing is supplied only for typed children, as an explicit hypothesis. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec BitAccess
  EARelationalSemantics EARelationalModelLaws EANativeOrder EAProofSyntaxPatterns
  EAProofNativeSyntaxValues EAProofNativeSyntaxConcat EAProofNativeSyntaxPrefix
  EAProofNativeSyntaxFork EAProofNativeSyntaxExtension EAProofNativeSyntaxShapes
  EAProofNativeSyntaxPatterns EAProofNativeAtomsValues EAProofNativeAtomsBounds
  EAProofNativeAtomsPrefix EAProofNativePrefixInduction.
Import ListNotations.
Unset Implicit Arguments.

Section NativeCompare.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eas_tagged_extension rho tags P Q x y l r o :
  eas_tagged_values M rho tags P x -> eas_tagged_values M rho tags Q y ->
  eas_concat_values M x l o -> eas_concat_values M y r o ->
  exists a b z, P a /\ Q b /\ eas_concat_values M a l z /\
    eas_concat_values M b r z /\ er_order M z o.
Proof.
  revert x y o. induction tags as [|tag tags IH]; intros x y o Hx Hy Hxl Hyr.
  - exists x,y,o. repeat split; assumption || apply ean_order_reflexive; assumption.
  - destruct Hx as [a [Ha HP]], Hy as [b [Hb HQ]].
    destruct (eas_prefix_extend M classic HM rho (true::tree_bits tag) a x l o Ha Hxl)
      as [u [Hau Hu]],
      (eas_prefix_extend M classic HM rho (true::tree_bits tag) b y r o Hb Hyr)
      as [v [Hbv Hv]].
    pose proof (eas_prefix_cancel M classic HM rho (true::tree_bits tag) u v o Hu Hv) as Euv.
    apply (proj2 (eas_concat_values_proper M classic HM b r u b r v
      (er_eq_refl M A b) (er_eq_refl M A r) Euv)) in Hbv.
    destruct (IH a b u HP HQ Hau Hbv) as (aa & bb & z & Haa & Hbb & Hal & Hbr & Hzu).
    exists aa,bb,z. repeat split; try assumption.
    exact (ean_order_transitive M classic HM z u o Hzu
      (eas_prefix_suffix_bound M classic HM rho (true::tree_bits tag) u o Hu)).
Qed.

Theorem eas_tagged_heads_unique rho tag tag' tags tags' P Q x y l r o :
  eas_tagged_values M rho (tag::tags) P x -> eas_tagged_values M rho (tag'::tags') Q y ->
  eas_concat_values M x l o -> eas_concat_values M y r o -> tag=tag'.
Proof.
  intros [a [Ha _]] [b [Hb _]] Hxl Hyr.
  destruct (eas_prefix_extend M classic HM rho (true::tree_bits tag) a x l o Ha Hxl) as [u [_ Hu]],
    (eas_prefix_extend M classic HM rho (true::tree_bits tag') b y r o Hb Hyr) as [v [_ Hv]].
  exact (proj1 (eas_fixed_fork_prefix_unique M classic HM rho tag tag' u v o Hu Hv)).
Qed.

Lemma eas_same_suffix x y l r o : eas_concat_values M x l o -> eas_concat_values M y r o ->
  er_equality M l r -> er_equality M x y.
Proof.
  intros Hx Hy E. apply (proj2 (eas_concat_values_proper M classic HM y l o y r o
    (er_eq_refl M A y) E (er_eq_refl M A o))) in Hy.
  exact (eas_concat_right_cancel M classic HM x y l o Hx Hy).
Qed.

Theorem eas_unary_compare (rho : er_valuation M) tags W a b x y :
  eas_unary_graph M (eas_tagged_pattern tags (EAPCode 0)) a x ->
  eas_unary_graph M (eas_tagged_pattern tags (EAPCode 0)) b y ->
  epr_compare M W a b -> epr_compare M W x y.
Proof.
  intros Hx Hy IH l r o Hl Hr Ho Hxl Hyr.
  apply (proj1 (eas_unary_shape M classic HM rho tags a x)) in Hx.
  apply (proj1 (eas_unary_shape M classic HM rho tags b y)) in Hy.
  destruct (eas_tagged_extension rho tags _ _ x y l r o Hx Hy Hxl Hyr)
    as (aa & bb & z & Ea & Eb & Hal & Hbr & Hzo).
  apply (proj1 (eas_concat_values_proper M classic HM aa l z a l z Ea
    (er_eq_refl M A l) (er_eq_refl M A z))) in Hal.
  apply (proj1 (eas_concat_values_proper M classic HM bb r z b r z Eb
    (er_eq_refl M A r) (er_eq_refl M A z))) in Hbr.
  destruct (IH l r z Hl Hr (ean_order_transitive M classic HM z o W Hzo Ho) Hal Hbr) as [_ Elr].
  split; [exact (eas_same_suffix x y l r o Hxl Hyr Elr)|exact Elr].
Qed.

Theorem eas_variable_compare (rho : er_valuation M) W n m x y :
  eas_var_graph M n x -> eas_var_graph M m y -> epr_compare M W x y.
Proof.
  intros Hx Hy l r o Hl Hr Ho Hxl Hyr.
  apply (proj1 (eas_variable_shape M classic HM rho n x)) in Hx.
  apply (proj1 (eas_variable_shape M classic HM rho m y)) in Hy.
  destruct (eas_tagged_extension rho [Atom 0] _ _ x y l r o Hx Hy Hxl Hyr)
    as (a & b & z & Ha & Hb & Hal & Hbr & Hzo).
  destruct (eana_atom_prefix_unique M classic HM n a m b l r z Ha Hb Hal Hbr) as [_ [_ Elr]].
  split; [exact (eas_same_suffix x y l r o Hxl Hyr Elr)|exact Elr].
Qed.

Theorem eas_fork_extensions (rho : er_valuation M) a b c a' b' c' l r o :
  eas_fork_values M a b c -> eas_fork_values M a' b' c' ->
  eas_concat_values M c l o -> eas_concat_values M c' r o ->
  exists sl sr z, eas_concat_values M b l sl /\ eas_concat_values M b' r sr /\
    eas_concat_values M a sl z /\ eas_concat_values M a' sr z /\
    er_order M z o /\ er_order M sl z /\ er_order M sr z.
Proof.
  intros Hc Hc' Hcl Hcr.
  destruct (eas_fork_split M classic HM rho a b c Hc) as [p [Hp Hpc]],
    (eas_fork_split M classic HM rho a' b' c' Hc') as [q [Hq Hqc]].
  destruct (eas_prefix_extend M classic HM rho [true] p c l o Hpc Hcl) as [u [Hpu Hu]],
    (eas_prefix_extend M classic HM rho [true] q c' r o Hqc Hcr) as [v [Hqv Hv]].
  apply (proj2 (eas_concat_values_proper M classic HM q r u q r v
    (er_eq_refl M A q) (er_eq_refl M A r) (eas_prefix_cancel M classic HM rho [true] u v o Hu Hv))) in Hqv.
  destruct (eas_concat_associate M classic HM a b l p u Hp Hpu) as [sl [Hsl Ha]],
    (eas_concat_associate M classic HM a' b' r q u Hq Hqv) as [sr [Hsr Hb]].
  exists sl,sr,u. repeat split; try assumption.
  - exact (eas_prefix_suffix_bound M classic HM rho [true] u o Hu).
  - exact (eana_concat_right_bound M classic HM a sl u Ha).
  - exact (eana_concat_right_bound M classic HM a' sr u Hb).
Qed.

Theorem eas_binary_compare (rho : er_valuation M) tags W a b a' b' x y :
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a b x ->
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a' b' y ->
  epr_compare M W a a' -> epr_compare M W b b' -> epr_compare M W x y.
Proof.
  intros Hx Hy IHa IHb l r o Hl Hr Ho Hxl Hyr.
  apply (proj1 (eas_binary_shape M classic HM rho tags a b x)) in Hx.
  apply (proj1 (eas_binary_shape M classic HM rho tags a' b' y)) in Hy.
  destruct (eas_tagged_extension rho tags _ _ x y l r o Hx Hy Hxl Hyr)
    as (p & q & z & Hp & Hq & Hpl & Hqr & Hzo).
  destruct (eas_fork_extensions rho a b p a' b' q l r z Hp Hq Hpl Hqr)
    as (sl & sr & u & Hbl & Hbr & Hasl & Hasr & Huz & Hslu & Hsru).
  assert (HuW : er_order M u W) by (exact (ean_order_transitive M classic HM u z W Huz
    (ean_order_transitive M classic HM z o W Hzo Ho))).
  assert (HslW : er_order M sl W) by (exact (ean_order_transitive M classic HM sl u W Hslu HuW)).
  assert (HsrW : er_order M sr W) by (exact (ean_order_transitive M classic HM sr u W Hsru HuW)).
  destruct (IHa sl sr u HslW HsrW HuW Hasl Hasr) as [_ Es].
  apply (proj2 (eas_concat_values_proper M classic HM b' r sl b' r sr
    (er_eq_refl M A b') (er_eq_refl M A r) Es)) in Hbr.
  destruct (IHb l r sl Hl Hr HslW Hbl Hbr) as [_ Elr].
  split; [exact (eas_same_suffix x y l r o Hxl Hyr Elr)|exact Elr].
Qed.

End NativeCompare.
Print Assumptions eas_tagged_extension.
Print Assumptions eas_variable_compare.
Print Assumptions eas_unary_compare.
Print Assumptions eas_binary_compare.
