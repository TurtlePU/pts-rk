(** Typed-source local views of the literal raw-term transform.  Output
    terms are not restricted: an actual substitution may still be foreign. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec BitAccess EARelationalSemantics
  EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofSyntaxTransformConstructors
  EAProofNativeAtomsValues EAProofNativeAtomsFunctionality EAProofNativePatterns EAProofNativeSyntaxValues
  EAProofNativeSyntaxPrefix EAProofNativeSyntaxFork EAProofNativeSyntaxShapes
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeSyntaxViews
  EAProofNativeSyntaxParsing EAProofNativeContextPatterns EAProofNativeTransformValues
  EAProofNativeTransformTerm EAProofNativeTransformRaw.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_h_term_row M R r d table C x y :=
  (exists n, eas_var_graph M n x /\ eant_variable M R r d n y) \/
  exists a b, er_order M a C /\ er_order M b C /\ ~er_order M x a /\
    eas_h_typed M true a /\ eas_unary_graph M eap_vh_pattern a x /\
    eas_unary_graph M eap_vh_pattern b y /\ eant_selected2 M table C a b.

Section NativeTermViews.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let rho := enc_values M [].

Theorem eant_fn1_zero_vh z a c : er_zero M z ->
  eant_pvalue M eapt_fn1_pattern a (er_default M) z c -> eas_unary_graph M eap_vh_pattern a c.
Proof.
  intros Hz H. apply (eant_fn1_shape M classic HM) in H as (atom & tail & Htail & Hatom & Hfork).
  destruct (er_term_total M A rho (eap_literal (word_code (tree_bits (Atom 0))))) as [four Hfour].
  assert (Hfouratom : eana_atom M z four).
  { left. split; [exact Hz|]. exact (proj1 (eana_literal_denote M HM rho (word_code (tree_bits (Atom 0))) four) Hfour). }
  pose proof (eana_atom_output_unique M classic HM z atom four Hatom Hfouratom) as E.
  assert (Hliteral : er_term_denote M rho (eap_literal (word_code (tree_bits (Atom 0)))) atom).
  { exact (proj2 (er_term_output_proper M A rho (eap_literal (word_code (tree_bits (Atom 0)))) atom four E) Hfour). }
  apply (proj2 (eas_unary_shape M classic HM rho [Atom 2;Atom 0] a c)).
  exists tail. split; [exact Htail|]. exists a. split; [|apply er_eq_refl,A].
  exact (proj1 (eas_fork_values_fixed_prefix M classic HM rho (tree_bits (Atom 0)) atom a tail Hliteral) Hfork).
Qed.

Lemma eant_heads_same_code tag tag' c :
  (exists a, eas_prefix M rho (true::tree_bits tag) a c) ->
  (exists b, eas_prefix M rho (true::tree_bits tag') b c) -> tag=tag'.
Proof.
  intros [a Ha] [b Hb]. exact (proj1 (eas_fixed_fork_prefix_unique M classic HM rho tag tag' a b c Ha Hb)).
Qed.

Theorem eant_typed_term_step R r d table C x y : eas_h_typed M true x ->
  eant_term_step M R r d table C x y -> eant_h_term_row M R r d table C x y.
Proof.
  intros Htyped H. destruct (eas_h_term_view M classic HM x Htyped) as [[n [_ Hvar]]|[a [Hxa [Ha Hvh]]]].
  - destruct H as [(m & Hm & Hsrc & HR)|[(f & Hf & Hconst & E)|[Hfn1|Hfn2]]].
    + left. exists m. split; [apply (proj1 (eant_var_value M classic HM (er_default M) (er_default M) m x)), Hsrc|exact HR].
    + exfalso. pose proof (eant_heads_same_code (Atom 0) (Atom 1) x
        (eas_variable_head M classic HM n x Hvar) (eant_fn0_head M classic HM f x Hconst)) as Etag. discriminate Etag.
    + destruct Hfn1 as (f & b & v & Hf & Hb & Hv & Hsrc & Hout & Hsel).
      apply (eant_fn1_shape M classic HM) in Hsrc as (atom & tail & Htail & _).
      exfalso. pose proof (eant_heads_same_code (Atom 0) (Atom 2) x
        (eas_variable_head M classic HM n x Hvar) ltac:(now exists tail)) as Etag. discriminate Etag.
    + destruct Hfn2 as (f & b & v & u & w & Hf & Hb & Hv & Hu & Hw & Hsrc & Hout & Hsel & Hsel').
      exfalso. pose proof (eant_heads_same_code (Atom 0) (Atom 3) x
        (eas_variable_head M classic HM n x Hvar) (eant_fn2_head M classic HM f b u x Hsrc)) as Etag. discriminate Etag.
  - destruct H as [(m & Hm & Hsrc & HR)|[(f & Hf & Hconst & E)|[Hfn1|Hfn2]]].
    + apply (eant_var_value M classic HM) in Hsrc. exfalso.
      pose proof (eant_heads_same_code (Atom 2) (Atom 0) x
        (eas_unary_head M classic HM (Atom 2) [Atom 0] a x Hvh) (eas_variable_head M classic HM m x Hsrc)) as Etag. discriminate Etag.
    + exfalso. pose proof (eant_heads_same_code (Atom 2) (Atom 1) x
        (eas_unary_head M classic HM (Atom 2) [Atom 0] a x Hvh) (eant_fn0_head M classic HM f x Hconst)) as Etag. discriminate Etag.
    + destruct Hfn1 as (f & b & v & Hf & Hb & Hv & Hsrc & Hout & Hsel).
      destruct (er_zero_total M A) as [z Hz].
      destruct (eant_fn1_injective M classic HM z f a b x (eant_vh_raw M classic HM z a x Hz Hvh) Hsrc) as [Ezf Eab].
      assert (Hfz : er_zero M f) by (exact (proj1 (er_zero_proper M A z f Ezf) Hz)).
      pose proof (eant_fn1_zero_vh f b x Hfz Hsrc) as Hbvh.
      right. exists b,v. split; [exact Hb|]. split; [exact Hv|]. split.
      * eapply (eas_unary_child_strict M classic HM); [right; apply EAWCodeRight, EAWCodeHere|exact Hbvh].
      * split; [exact (proj1 (eas_h_typed_proper M HM true a b Eab) Ha)|].
        split; [exact Hbvh|]. split; [exact (eant_fn1_zero_vh f v y Hfz Hout)|exact Hsel].
    + destruct Hfn2 as (f & b & v & u & w & Hf & Hb & Hv & Hu & Hw & Hsrc & Hout & Hsel & Hsel').
      exfalso. pose proof (eant_heads_same_code (Atom 2) (Atom 3) x
        (eas_unary_head M classic HM (Atom 2) [Atom 0] a x Hvh) (eant_fn2_head M classic HM f b u x Hsrc)) as Etag. discriminate Etag.
Qed.

End NativeTermViews.
Print Assumptions eant_fn1_zero_vh.
Print Assumptions eant_typed_term_step.
