(** Mixed prefix freedom for formula-transform outputs, including raw
    substitution outputs whose unused replacement is outside H. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingSyntax EABoundedStrongInduction
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyped
  EAProofNativeSyntaxShapes EAProofNativeSyntaxTyping EAProofNativeSyntaxViews EAProofNativeSyntaxTags
  EAProofNativeSyntaxCompare EAProofNativeSyntaxParsing EAProofNativePrefixInduction
  EAProofNativeTransformValues EAProofNativeTransformGraph EAProofNativeTransformFormula
  EAProofNativeTransformSource EAProofNativeMixedFormulaTargetInduction.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_formula_targets M R r d table C kind a b := match kind with
  | EAS_Eq | EAS_Mem => exists a' b', er_order M a' C /\ er_order M a C /\
      er_order M b' C /\ er_order M b C /\
      eant_term_transform M R r d a' a /\ eant_term_transform M R r d b' b
  | EAS_Imp => exists a' b', er_order M a' C /\ er_order M a C /\
      er_order M b' C /\ er_order M b C /\
      eant_selected3 M table C d a' a /\ eant_selected3 M table C d b' b
  | EAS_Not | EAS_All => exists a' next, er_order M a' C /\ er_order M a C /\
      eant_next M (match kind with EAS_All => true | _ => false end) d next /\
      er_order M next C /\ eant_selected3 M table C next a' a
  end.

Lemma eant_formula_target_cases M R r d table C x y : eant_formula_step M R r d table C x y ->
  exists kind a b, eas_formula_value M kind a b y /\ eant_formula_targets M R r d table C kind a b.
Proof.
  intros [H|[H|[H|[H|H]]]].
  - destruct H as (a & a' & b & b' & Ha & Ha' & Hb & Hb' & Hsource & Htarget & Hleft & Hright).
    exists EAS_Eq,a',b'. split; [exact Htarget|]. exists a,b. do 4 (split; [assumption|]). auto.
  - destruct H as (a & a' & b & b' & Ha & Ha' & Hb & Hb' & Hsource & Htarget & Hleft & Hright).
    exists EAS_Mem,a',b'. split; [exact Htarget|]. exists a,b. do 4 (split; [assumption|]). auto.
  - destruct H as (a & a' & b & b' & Ha & Ha' & Hb & Hb' & Hsource & Htarget & Hleft & Hright).
    exists EAS_Imp,a',b'. split; [exact Htarget|]. exists a,b. do 4 (split; [assumption|]). auto.
  - destruct H as (a & a' & Ha & Ha' & Hsource & Htarget & next & Hnext & HnextC & Hselected).
    exists EAS_Not,a',a'. split; [exact Htarget|]. exists a,next. do 4 (split; [assumption|]). exact Hselected.
  - destruct H as (a & a' & Ha & Ha' & Hsource & Htarget & next & Hnext & HnextC & Hselected).
    exists EAS_All,a',a'. split; [exact Htarget|]. exists a,next. do 4 (split; [assumption|]). exact Hselected.
Qed.

Section MixedFormulaTargetPrefix.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let rho := enc_values M [].
Variable R : formula.
Variable replacement : er_carrier M.
Hypothesis Hterms : forall W depth x source out, eas_h_typed M true x ->
  eant_term_transform M R replacement depth source out -> epr_compare M W x out.

Lemma eant_mixed_formula_target_step hcap C W HT HF table x depth source out :
  eas_h_closed M hcap HT HF ->
  (forall z, ~er_order M x z -> epr_mixed_formula_target_property M hcap C W HF table z) ->
  er_order M x hcap -> er_order M depth C -> eas_h_formula_step M HT HF x ->
  eant_formula_step M R replacement depth table C source out -> epr_compare M W x out.
Proof.
  intros HH IH Hxcap Hdepth Hx Hy.
  destruct (eas_formula_step_cases M HT HF x Hx) as (kind & a & b & HC & HG),
    (eant_formula_target_cases M R replacement depth table C source out Hy) as (kind' & a' & b' & HG' & HC').
  intros l rr o Hl Hr Ho Hxl Hyr.
  pose proof (eas_formula_extension_kind M classic HM kind kind' a b a' b' x out l rr o HG HG' Hxl Hyr) as E.
  subst kind'. destruct kind; cbn [eas_formula_children eas_formula_value eant_formula_targets] in HC, HC', HG, HG'.
  - destruct HC as [Hxa [Hxb [Ha Hb]]], HC' as (asource & bsource & Has & Ha'C & Hbs & Hb'C & Hta & Htb).
    exact (eas_binary_compare M classic HM rho [Atom 0] W a b a' b' x out HG HG'
      (Hterms W depth a asource a' (eas_selected_typed M classic HM hcap HT HF true a HH
        (eas_strict_cap M classic HM a x hcap Hxa Hxcap) Ha) Hta)
      (Hterms W depth b bsource b' (eas_selected_typed M classic HM hcap HT HF true b HH
        (eas_strict_cap M classic HM b x hcap Hxb Hxcap) Hb) Htb) l rr o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa [Hxb [Ha Hb]]], HC' as (asource & bsource & Has & Ha'C & Hbs & Hb'C & Hta & Htb).
    exact (eas_binary_compare M classic HM rho [Atom 2;Atom 0] W a b a' b' x out HG HG'
      (Hterms W depth a asource a' (eas_selected_typed M classic HM hcap HT HF true a HH
        (eas_strict_cap M classic HM a x hcap Hxa Hxcap) Ha) Hta)
      (Hterms W depth b bsource b' (eas_selected_typed M classic HM hcap HT HF true b HH
        (eas_strict_cap M classic HM b x hcap Hxb Hxcap) Hb) Htb) l rr o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa [Hxb [Ha Hb]]], HC' as (asource & bsource & Has & Ha'C & Hbs & Hb'C & Hta & Htb).
    exact (eas_binary_compare M classic HM rho [Atom 4] W a b a' b' x out HG HG'
      (IH a Hxa (eas_strict_cap M classic HM a x hcap Hxa Hxcap) Ha depth asource a' Hdepth Has Ha'C Hta)
      (IH b Hxb (eas_strict_cap M classic HM b x hcap Hxb Hxcap) Hb depth bsource b' Hdepth Hbs Hb'C Htb)
      l rr o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa Ha], HC' as (asource & next & Has & Ha'C & Hnext & HnextC & Hta).
    exact (eas_unary_compare M classic HM rho [Atom 5] W a a' x out HG HG'
      (IH a Hxa (eas_strict_cap M classic HM a x hcap Hxa Hxcap) Ha next asource a' HnextC Has Ha'C Hta)
      l rr o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa Ha], HC' as (asource & next & Has & Ha'C & Hnext & HnextC & Hta).
    exact (eas_unary_compare M classic HM rho [Atom 6] W a a' x out HG HG'
      (IH a Hxa (eas_strict_cap M classic HM a x hcap Hxa Hxcap) Ha next asource a' HnextC Has Ha'C Hta)
      l rr o Hl Hr Ho Hxl Hyr).
Qed.

Theorem eant_closed_mixed_formula_target_prefix hcap C W HT HF table :
  eas_h_closed M hcap HT HF -> eant_formula_closed M R replacement table C ->
  forall x, epr_mixed_formula_target_property M hcap C W HF table x.
Proof.
  intros HH HC. apply (ean_bounded_strong_induction M classic HM
    (epr_mixed_formula_target_property M hcap C W HF table)
    (epr_mixed_formula_target_definable M classic HM hcap C W HF table)).
  intros x IH Hx Hsel depth source out Hdepth Hsource Hout Hselected.
  exact (eant_mixed_formula_target_step hcap C W HT HF table x depth source out HH IH Hx Hdepth
    (eas_h_formulas_closed M hcap HT HF HH x Hx Hsel) (HC depth source out Hdepth Hsource Hout Hselected)).
Qed.

Theorem eant_formula_target_selected_compare W C table depth source out x :
  eas_h_typed M false x -> eant_formula_closed M R replacement table C ->
  er_order M depth C -> er_order M source C -> er_order M out C ->
  eant_selected3 M table C depth source out -> epr_compare M W x out.
Proof.
  intros Hx HC Hd Hsource Hout Hsel.
  destruct (eas_h_typed_diagram M classic HM false x Hx) as (HT & HF & HH & Hbit).
  exact (eant_closed_mixed_formula_target_prefix x C W HT HF table HH HC x
    (ean_order_reflexive M classic HM x) Hbit depth source out Hd Hsource Hout Hsel).
Qed.

Theorem eant_formula_binary_targets_injective tags C table depth a b a' b' source code :
  eas_h_typed M false a -> eant_formula_closed M R replacement table C ->
  er_order M depth C -> er_order M source C -> er_order M a' C -> eant_selected3 M table C depth source a' ->
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a b code ->
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a' b' code ->
  er_equality M a a' /\ er_equality M b b'.
Proof.
  intros Ha HC Hd Hsource Ha' Hsel. apply (eant_binary_injective_by_compare M classic HM tags a b a' b' code).
  intro W. exact (eant_formula_target_selected_compare W C table depth source a' a Ha HC Hd Hsource Ha' Hsel).
Qed.

End MixedFormulaTargetPrefix.
Print Assumptions eant_closed_mixed_formula_target_prefix.
Print Assumptions eant_formula_target_selected_compare.
Print Assumptions eant_formula_binary_targets_injective.
