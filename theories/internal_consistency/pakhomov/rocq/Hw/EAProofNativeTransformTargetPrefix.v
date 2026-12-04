(** Prefix freedom on raw transformation outputs.  The variable output
    premise is discharged by actual lift/rename/substitution clauses, and
    does not add a language guard to the raw replacement term. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingAlgebra EANativeCodingSyntax EABoundedStrongInduction
  EAProofSyntaxHConstructors EAProofSyntaxTransformConstructors EAProofSyntaxTransformTermInstances EAProofSyntaxTransformSubstitution
  EAProofNativeSyntaxValues EAProofNativeSyntaxPrefix EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyped
  EAProofNativeSyntaxTyping EAProofNativeSyntaxViews EAProofNativeSyntaxParsing EAProofNativeSyntaxCompare
  EAProofNativeSyntaxDeterminacy EAProofNativePrefixInduction EAProofNativeMixedTargetInduction
  EAProofNativeTransformValues EAProofNativeTransformTerm EAProofNativeTransformGraph
  EAProofNativeTransformRaw EAProofNativeTransformPrefix EAProofNativeTransformVariable.
Import ListNotations.
Unset Implicit Arguments.

Section TargetPrefix.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let rho := enc_values M [].

Lemma eant_const_target_head f source out :
  eant_pvalue M eapt_fn0_pattern (er_default M) (er_default M) f source ->
  er_equality M out source -> exists tail, eas_prefix M rho (true::tree_bits (Atom 1)) tail out.
Proof.
  intros H E. destruct (eant_fn0_head M classic HM f source H) as [tail Htail].
  exists tail. exact (proj1 (eas_prefix_proper M classic HM rho (true::tree_bits (Atom 1))
    tail source tail out (er_eq_refl M A tail) (er_eq_sym M A out source E)) Htail).
Qed.

Theorem eant_closed_mixed_target_prefix hcap C W HT HF table R replacement d :
  eas_h_closed M hcap HT HF -> eant_term_closed M R replacement d table C ->
  (forall i out x, eant_variable M R replacement d i out -> eas_h_typed M true x -> epr_compare M W x out) ->
  forall x, epr_mixed_target_property M hcap C W HT table x.
Proof.
  intros HH HC HV. apply (ean_bounded_strong_induction M classic HM
    (epr_mixed_target_property M hcap C W HT table)
    (epr_mixed_target_definable M classic HM hcap C W HT table)).
  intros x IH Hx Hbit source out Hsource Hout Hsel.
  pose proof (eas_h_terms_closed M hcap HT HF HH x Hx Hbit) as HX.
  destruct (HC source out Hsource Hout Hsel) as [Hvar|[Hconst|[Hfn1|Hfn2]]].
  - destruct Hvar as (i & Hi & HG & HR). exact (HV i out x HR
      (eas_selected_typed M classic HM hcap HT HF true x HH Hx Hbit)).
  - destruct Hconst as (f & Hf & HG & E).
    destruct HX as [[i [_ Hvar]]|[a [Hxa [Ha Hvh]]]]; intros l rr o Hl Hr Ho Hxl Houto; exfalso.
    + pose proof (eant_extension_heads M classic HM (Atom 0) (Atom 1) x out l rr o
        (eas_variable_head M classic HM i x Hvar) (eant_const_target_head f source out HG E) Hxl Houto) as Etag.
      discriminate Etag.
    + pose proof (eant_extension_heads M classic HM (Atom 2) (Atom 1) x out l rr o
        (eas_unary_head M classic HM (Atom 2) [Atom 0] a x Hvh)
        (eant_const_target_head f source out HG E) Hxl Houto) as Etag. discriminate Etag.
  - destruct Hfn1 as (f & a & b & Hf & Ha & Hb & HG & HG' & Hab).
    destruct HX as [[i [_ Hvar]]|[u [Hxu [Hu Hvh]]]].
    + intros l rr o Hl Hr Ho Hxl Houto. exfalso.
      pose proof (eant_extension_heads M classic HM (Atom 0) (Atom 2) x out l rr o
        (eas_variable_head M classic HM i x Hvar)
        (eant_raw_unary_head M classic HM f b out HG') Hxl Houto) as Etag. discriminate Etag.
    + destruct (er_zero_total M A) as [z Hz].
      exact (eant_fn1_compare M classic HM W z f u b x out
        (eant_vh_raw M classic HM z u x Hz Hvh) HG'
        (IH u Hxu (eas_strict_cap M classic HM u x hcap Hxu Hx) Hu a b Ha Hb Hab)).
  - destruct Hfn2 as (f & a & b & u & v & Hf & Ha & Hb & Hu & Hv & HG & HG' & Hab & Huv).
    destruct HX as [[i [_ Hvar]]|[child [Hxc [Hchild Hvh]]]]; intros l rr o Hl Hr Ho Hxl Houto; exfalso.
    + pose proof (eant_extension_heads M classic HM (Atom 0) (Atom 3) x out l rr o
        (eas_variable_head M classic HM i x Hvar)
        (eant_fn2_head M classic HM f b v out HG') Hxl Houto) as Etag. discriminate Etag.
    + pose proof (eant_extension_heads M classic HM (Atom 2) (Atom 3) x out l rr o
        (eas_unary_head M classic HM (Atom 2) [Atom 0] child x Hvh)
        (eant_fn2_head M classic HM f b v out HG') Hxl Houto) as Etag. discriminate Etag.
Qed.

Theorem eant_term_target_compare W R r d x source out :
  (forall i target h, eant_variable M R r d i target -> eas_h_typed M true h -> epr_compare M W h target) ->
  eas_h_typed M true x -> eant_term_transform M R r d source out -> epr_compare M W x out.
Proof.
  intros HV Hx HG. destruct (eas_h_typed_diagram M classic HM true x Hx) as (HT & HF & HH & Hbit).
  destruct (eant_term_transform_diagram M classic HM R r d source out HG)
    as (C & limit & Hsum & Hlimit & table & Htable & Hroot & HC).
  exact (eant_closed_mixed_target_prefix x C W HT HF table R r d HH HC HV x
    (ean_order_reflexive M classic HM x) Hbit source out
    (ean_add_lower_left M classic HM source out C Hsum)
    (ean_add_lower_right M classic HM source out C Hsum) Hroot).
Qed.

Lemma eant_typed_term_compare W x y : eas_h_typed M true x -> eas_h_typed M true y -> epr_compare M W x y.
Proof.
  intros Hx Hy l rr o Hl Hr Ho Hxl Hyr.
  exact (eas_h_typed_prefix_free M classic HM true x y l rr o Hx Hy Hxl Hyr).
Qed.

Theorem eant_lift_target_compare W r d x source out : eas_h_typed M true x ->
  eant_term_transform M eapt_lift_variable r d source out -> epr_compare M W x out.
Proof.
  apply (eant_term_target_compare W eapt_lift_variable r d x source out).
  intros i target h HR Hh. apply (eant_lift_variable_denote M classic HM) in HR as [j [_ Hvar]].
  exact (eant_typed_term_compare W h target Hh (eas_h_var_typed M classic HM j target Hvar)).
Qed.

Theorem eant_subst_variable_compare W r d i out x :
  eant_variable M eapt_subst_variable r d i out -> eas_h_typed M true x -> epr_compare M W x out.
Proof.
  intros HR Hx. apply (eant_subst_variable_denote M classic HM) in HR
    as [[_ Hvar]|[[_ [z [_ Hlift]]]|[j [_ [_ [_ Hvar]]]]]].
  - exact (eant_typed_term_compare W x out Hx (eas_h_var_typed M classic HM i out Hvar)).
  - exact (eant_lift_target_compare W z d x r out Hx Hlift).
  - exact (eant_typed_term_compare W x out Hx (eas_h_var_typed M classic HM j out Hvar)).
Qed.

Theorem eant_subst_target_compare W r d x source out : eas_h_typed M true x ->
  eant_term_transform M eapt_subst_variable r d source out -> epr_compare M W x out.
Proof.
  apply (eant_term_target_compare W eapt_subst_variable r d x source out).
  intros i target h HR Hh. exact (eant_subst_variable_compare W r d i target h HR Hh).
Qed.

End TargetPrefix.
Print Assumptions eant_closed_mixed_target_prefix.
Print Assumptions eant_lift_target_compare.
Print Assumptions eant_subst_target_compare.
