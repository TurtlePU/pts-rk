(** Prefix freedom between an H term and a source selected by the exact
    raw-term transformation diagram.  This closes the untyped-hole boundary
    before formula transform rows may be aligned with H constructors. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec BitAccess EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativeCodingAlgebra EANativeCodingSyntax
  EAAckermannBits EABoundedStrongInduction EAProofSyntaxHConstructors EAProofSyntaxTransformConstructors
  EAProofNativeSyntaxValues EAProofNativeSyntaxPrefix EAProofNativeSyntaxExtension
  EAProofNativeSyntaxShapes EAProofNativeSyntaxPatterns EAProofNativeSyntaxCompare
  EAProofNativeSyntaxTyped EAProofNativeSyntaxTyping EAProofNativeSyntaxParsing
  EAProofNativePrefixInduction EAProofNativeAtomsBounds EAProofNativeTransformValues
  EAProofNativeTransformTerm EAProofNativeTransformGraph EAProofNativeTransformRaw
  EAProofNativeMixedPrefixInduction.
Import ListNotations.
Unset Implicit Arguments.

Section MixedPrefix.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let rho := enc_values M [].

Lemma eant_extension_heads tag tag' x y l r o :
  (exists a, eas_prefix M rho (true::tree_bits tag) a x) ->
  (exists b, eas_prefix M rho (true::tree_bits tag') b y) ->
  eas_concat_values M x l o -> eas_concat_values M y r o -> tag=tag'.
Proof.
  intros [a Ha] [b Hb] Hxl Hyr.
  destruct (eas_prefix_extend M classic HM rho (true::tree_bits tag) a x l o Ha Hxl) as [u [_ Hu]],
    (eas_prefix_extend M classic HM rho (true::tree_bits tag') b y r o Hb Hyr) as [v [_ Hv]].
  exact (proj1 (eas_fixed_fork_prefix_unique M classic HM rho tag tag' u v o Hu Hv)).
Qed.
Lemma eant_raw_unary_head f a c : eant_pvalue M eapt_fn1_pattern a (er_default M) f c ->
  exists tail, eas_prefix M rho (true::tree_bits (Atom 2)) tail c.
Proof.
  intro H. apply (eant_fn1_shape M classic HM) in H as (atom & tail & Htail & _). now exists tail.
Qed.

Lemma eant_mixed_step hcap C W HT table R replacement d x y out :
  (forall z, ~er_order M x z -> epr_mixed_property M hcap C W HT table z) ->
  er_order M x hcap -> eas_h_term_step M HT x -> eant_term_step M R replacement d table C y out ->
  epr_compare M W x y.
Proof.
  intros IH Hxcap Hx Hy. destruct Hx as [[n [_ Hx]]|[a [Hxa [Ha Hx]]]].
  - destruct Hy as [(m & Hm & Hvar & HR)|[(f & Hf & Hconst & E)|[Hfn1|Hfn2]]].
    + apply (eant_var_value M classic HM) in Hvar.
      exact (eas_variable_compare M classic HM rho W n m x y Hx Hvar).
    + intros l r o Hl Hr Ho Hxl Hyr. exfalso.
      pose proof (eant_extension_heads (Atom 0) (Atom 1) x y l r o
        (eas_variable_head M classic HM n x Hx) (eant_fn0_head M classic HM f y Hconst) Hxl Hyr) as Etag. discriminate Etag.
    + destruct Hfn1 as (f & b & v & Hf & Hb & Hv & Hsource & Htarget & Hsel).
      intros l r o Hl Hr Ho Hxl Hyr. exfalso.
      pose proof (eant_extension_heads (Atom 0) (Atom 2) x y l r o
        (eas_variable_head M classic HM n x Hx) (eant_raw_unary_head f b y Hsource) Hxl Hyr) as Etag. discriminate Etag.
    + destruct Hfn2 as (f & b & v & u & w & Hf & Hb & Hv & Hu & Hw & Hsource & Htarget & Hsel & Hsel').
      intros l r o Hl Hr Ho Hxl Hyr. exfalso.
      pose proof (eant_extension_heads (Atom 0) (Atom 3) x y l r o
        (eas_variable_head M classic HM n x Hx) (eant_fn2_head M classic HM f b u y Hsource) Hxl Hyr) as Etag. discriminate Etag.
  - destruct Hy as [(m & Hm & Hvar & HR)|[(f & Hf & Hconst & E)|[Hfn1|Hfn2]]].
    + apply (eant_var_value M classic HM) in Hvar. intros l r o Hl Hr Ho Hxl Hyr. exfalso.
      pose proof (eant_extension_heads (Atom 2) (Atom 0) x y l r o
        (eas_unary_head M classic HM (Atom 2) [Atom 0] a x Hx)
        (eas_variable_head M classic HM m y Hvar) Hxl Hyr) as Etag. discriminate Etag.
    + intros l r o Hl Hr Ho Hxl Hyr. exfalso.
      pose proof (eant_extension_heads (Atom 2) (Atom 1) x y l r o
        (eas_unary_head M classic HM (Atom 2) [Atom 0] a x Hx)
        (eant_fn0_head M classic HM f y Hconst) Hxl Hyr) as Etag. discriminate Etag.
    + destruct Hfn1 as (f & b & v & Hf & Hb & Hv & Hsource & Htarget & Hsel).
      destruct (er_zero_total M A) as [z Hz].
      exact (eant_fn1_compare M classic HM W z f a b x y
        (eant_vh_raw M classic HM z a x Hz Hx) Hsource
        (IH a Hxa (eas_strict_cap M classic HM a x hcap Hxa Hxcap) Ha b v Hb Hv Hsel)).
    + destruct Hfn2 as (f & b & v & u & w & Hf & Hb & Hv & Hu & Hw & Hsource & Htarget & Hsel & Hsel').
      intros l r o Hl Hr Ho Hxl Hyr. exfalso.
      pose proof (eant_extension_heads (Atom 2) (Atom 3) x y l r o
        (eas_unary_head M classic HM (Atom 2) [Atom 0] a x Hx)
        (eant_fn2_head M classic HM f b u y Hsource) Hxl Hyr) as Etag. discriminate Etag.
Qed.

Theorem eant_closed_mixed_prefix hcap C W HT HF table R r d :
  eas_h_closed M hcap HT HF -> eant_term_closed M R r d table C ->
  forall x, epr_mixed_property M hcap C W HT table x.
Proof.
  intros HH HC. apply (ean_bounded_strong_induction M classic HM
    (epr_mixed_property M hcap C W HT table) (epr_mixed_definable M classic HM hcap C W HT table)).
  intros x IH Hx Hsel y out Hy Hout Hselected.
  exact (eant_mixed_step hcap C W HT table R r d x y out IH Hx
    (eas_h_terms_closed M hcap HT HF HH x Hx Hsel) (HC y out Hy Hout Hselected)).
Qed.

Theorem eant_term_source_compare W R r d x y out :
  eas_h_typed M true x -> eant_term_transform M R r d y out -> epr_compare M W x y.
Proof.
  intros Hx Hy. destruct (eas_h_typed_diagram M classic HM true x Hx) as (HT & HF & HH & Hsel).
  destruct (eant_term_transform_diagram M classic HM R r d y out Hy) as (C & limit & Hsum & Hlimit & table & Htable & Hroot & HC).
  exact (eant_closed_mixed_prefix x C W HT HF table R r d HH HC x
    (ean_order_reflexive M classic HM x) Hsel y out
    (ean_add_lower_left M classic HM y out C Hsum) (ean_add_lower_right M classic HM y out C Hsum) Hroot).
Qed.

Theorem eant_term_source_prefix_free R r d x y out l rr o :
  eas_h_typed M true x -> eant_term_transform M R r d y out ->
  eas_concat_values M x l o -> eas_concat_values M y rr o -> er_equality M x y /\ er_equality M l rr.
Proof.
  intros Hx Hy Hxl Hyr. exact (eant_term_source_compare o R r d x y out Hx Hy l rr o
    (eana_concat_right_bound M classic HM x l o Hxl) (eana_concat_right_bound M classic HM y rr o Hyr)
    (ean_order_reflexive M classic HM o) Hxl Hyr).
Qed.

End MixedPrefix.
Print Assumptions eant_closed_mixed_prefix.
Print Assumptions eant_term_source_compare.
Print Assumptions eant_term_source_prefix_free.
