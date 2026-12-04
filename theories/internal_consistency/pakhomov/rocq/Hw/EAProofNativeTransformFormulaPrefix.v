(** Native mixed prefix freedom for formula-transform sources.  The
    induction follows a typed H diagram; raw term holes are handled by the
    separately checked mixed term parsing theorem. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingSyntax EAAckermannBits EABoundedStrongInduction
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyped
  EAProofNativeSyntaxShapes
  EAProofNativeSyntaxTyping EAProofNativeSyntaxViews EAProofNativeSyntaxTags
  EAProofNativeSyntaxCompare EAProofNativeSyntaxParsing EAProofNativePrefixInduction
  EAProofNativeTransformValues EAProofNativeTransformGraph EAProofNativeTransformFormula
  EAProofNativeTransformPrefix EAProofNativeTransformSource EAProofNativeMixedFormulaInduction.
Import ListNotations.
Unset Implicit Arguments.

Section MixedFormulaPrefix.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let rho := enc_values M [].

Lemma eant_mixed_formula_step hcap C W HT HF table R r x depth y out :
  eas_h_closed M hcap HT HF ->
  (forall z, ~er_order M x z -> epr_mixed_formula_property M hcap C W HF table z) ->
  er_order M x hcap -> er_order M depth C -> eas_h_formula_step M HT HF x ->
  eant_formula_step M R r depth table C y out -> epr_compare M W x y.
Proof.
  intros HH IH Hxcap Hdepth Hx Hy.
  destruct (eas_formula_step_cases M HT HF x Hx) as (kind & a & b & HC & HG),
    (eant_formula_source_cases M R r depth table C y out Hy) as (kind' & a' & b' & HG' & HC').
  intros l rr o Hl Hr Ho Hxl Hyr.
  pose proof (eas_formula_extension_kind M classic HM kind kind' a b a' b' x y l rr o HG HG' Hxl Hyr) as E. subst kind'.
  destruct kind; cbn [eas_formula_children eas_formula_value eant_formula_sources] in HC, HC', HG, HG'.
  - destruct HC as [Hxa [Hxb [Ha Hb]]], HC' as (aout & bout & Ha'C & Haout & Hb'C & Hbout & Hta & Htb).
    exact (eas_binary_compare M classic HM rho [Atom 0] W a b a' b' x y HG HG'
      (eant_term_source_compare M classic HM W R r depth a a' aout
        (eas_selected_typed M classic HM hcap HT HF true a HH (eas_strict_cap M classic HM a x hcap Hxa Hxcap) Ha) Hta)
      (eant_term_source_compare M classic HM W R r depth b b' bout
        (eas_selected_typed M classic HM hcap HT HF true b HH (eas_strict_cap M classic HM b x hcap Hxb Hxcap) Hb) Htb)
      l rr o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa [Hxb [Ha Hb]]], HC' as (aout & bout & Ha'C & Haout & Hb'C & Hbout & Hta & Htb).
    exact (eas_binary_compare M classic HM rho [Atom 2;Atom 0] W a b a' b' x y HG HG'
      (eant_term_source_compare M classic HM W R r depth a a' aout
        (eas_selected_typed M classic HM hcap HT HF true a HH (eas_strict_cap M classic HM a x hcap Hxa Hxcap) Ha) Hta)
      (eant_term_source_compare M classic HM W R r depth b b' bout
        (eas_selected_typed M classic HM hcap HT HF true b HH (eas_strict_cap M classic HM b x hcap Hxb Hxcap) Hb) Htb)
      l rr o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa [Hxb [Ha Hb]]], HC' as (aout & bout & Ha'C & Haout & Hb'C & Hbout & Hta & Htb).
    exact (eas_binary_compare M classic HM rho [Atom 4] W a b a' b' x y HG HG'
      (IH a Hxa (eas_strict_cap M classic HM a x hcap Hxa Hxcap) Ha depth a' aout Hdepth Ha'C Haout Hta)
      (IH b Hxb (eas_strict_cap M classic HM b x hcap Hxb Hxcap) Hb depth b' bout Hdepth Hb'C Hbout Htb)
      l rr o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa Ha], HC' as (aout & next & Ha'C & Haout & Hnext & HnextC & Hta).
    exact (eas_unary_compare M classic HM rho [Atom 5] W a a' x y HG HG'
      (IH a Hxa (eas_strict_cap M classic HM a x hcap Hxa Hxcap) Ha next a' aout HnextC Ha'C Haout Hta)
      l rr o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa Ha], HC' as (aout & next & Ha'C & Haout & Hnext & HnextC & Hta).
    exact (eas_unary_compare M classic HM rho [Atom 6] W a a' x y HG HG'
      (IH a Hxa (eas_strict_cap M classic HM a x hcap Hxa Hxcap) Ha next a' aout HnextC Ha'C Haout Hta)
      l rr o Hl Hr Ho Hxl Hyr).
Qed.

Theorem eant_closed_mixed_formula_prefix hcap C W HT HF table R r :
  eas_h_closed M hcap HT HF -> eant_formula_closed M R r table C ->
  forall x, epr_mixed_formula_property M hcap C W HF table x.
Proof.
  intros HH HC. apply (ean_bounded_strong_induction M classic HM
    (epr_mixed_formula_property M hcap C W HF table)
    (epr_mixed_formula_definable M classic HM hcap C W HF table)).
  intros x IH Hx Hsel depth y out Hdepth Hy Hout Hselected.
  exact (eant_mixed_formula_step hcap C W HT HF table R r x depth y out HH IH Hx Hdepth
    (eas_h_formulas_closed M hcap HT HF HH x Hx Hsel) (HC depth y out Hdepth Hy Hout Hselected)).
Qed.

Theorem eant_formula_selected_compare W C table R r depth y out x :
  eas_h_typed M false x -> eant_formula_closed M R r table C ->
  er_order M depth C -> er_order M y C -> er_order M out C ->
  eant_selected3 M table C depth y out -> epr_compare M W x y.
Proof.
  intros Hx HC Hd Hy Ho Hsel.
  destruct (eas_h_typed_diagram M classic HM false x Hx) as (HT & HF & HH & Hbit).
  exact (eant_closed_mixed_formula_prefix x C W HT HF table R r HH HC x
    (ean_order_reflexive M classic HM x) Hbit depth y out Hd Hy Ho Hsel).
Qed.

Theorem eant_formula_binary_sources_injective tags C table R r depth a b a' b' out c :
  eas_h_typed M false a -> eant_formula_closed M R r table C ->
  er_order M depth C -> er_order M a' C -> er_order M out C -> eant_selected3 M table C depth a' out ->
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a b c ->
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a' b' c ->
  er_equality M a a' /\ er_equality M b b'.
Proof.
  intros Ha HC Hd Ha' Ho Hsel. apply (eant_binary_injective_by_compare M classic HM tags a b a' b' c). intro W.
  exact (eant_formula_selected_compare W C table R r depth a' out a Ha HC Hd Ha' Ho Hsel).
Qed.

End MixedFormulaPrefix.
Print Assumptions eant_closed_mixed_formula_prefix.
Print Assumptions eant_formula_selected_compare.
Print Assumptions eant_formula_binary_sources_injective.
