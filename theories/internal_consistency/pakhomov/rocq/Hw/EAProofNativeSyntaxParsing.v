(** Native typed prefix freedom for the exact H grammar.  The simultaneous
    induction predicate is the explicitly checked original-EA Delta0 formula
    in EAProofNativePrefixInduction; both diagrams may be nonstandard. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec BitAccess
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeCodingSyntax
  EANativeEvalTactics EAAckermannSyntax EAAckermannBits EABoundedStrongInduction
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofNativeSyntaxValues
  EAProofNativeSyntaxPrefix EAProofNativeSyntaxExtension EAProofNativeSyntaxShapes
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyped EAProofNativeSyntaxTags
  EAProofNativeSyntaxCompare EAProofNativePrefixInduction.
Import ListNotations.
Unset Implicit Arguments.

Definition eas_formula_value M kind a b c := match kind with
  | EAS_Eq => eas_binary_graph M eap_eq_pattern a b c
  | EAS_Mem => eas_binary_graph M eap_mem_pattern a b c
  | EAS_Imp => eas_binary_graph M eap_imp_pattern a b c
  | EAS_Not => eas_unary_graph M eap_not_pattern a c
  | EAS_All => eas_unary_graph M eap_all_pattern a c end.
Definition eas_formula_children M terms formulas kind a b c := match kind with
  | EAS_Eq | EAS_Mem => ~er_order M c a /\ ~er_order M c b /\
      eaa_member M a terms /\ eaa_member M b terms
  | EAS_Imp => ~er_order M c a /\ ~er_order M c b /\
      eaa_member M a formulas /\ eaa_member M b formulas
  | EAS_Not | EAS_All => ~er_order M c a /\ eaa_member M a formulas end.

Section NativeParsing.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let rho := enc_values M [].

Lemma eas_strict_cap a c cap : ~er_order M c a -> er_order M c cap -> er_order M a cap.
Proof.
  intros Hca Hcap. apply (ean_order_transitive M classic HM a c cap); [|exact Hcap].
  destruct (ean_order_total M classic HM a c); tauto.
Qed.

Lemma eas_unary_head tag tags a c :
  eas_unary_graph M (eas_tagged_pattern (tag::tags) (EAPCode 0)) a c ->
  exists b, eas_prefix M rho (true::tree_bits tag) b c.
Proof.
  intro H. apply (proj1 (eas_unary_shape M classic HM rho (tag::tags) a c)) in H.
  destruct H as [b [Hb _]]. now exists b.
Qed.
Lemma eas_binary_head tag tags a b c :
  eas_binary_graph M (eas_tagged_pattern (tag::tags) (EAPFork (EAPCode 0) (EAPCode 1))) a b c ->
  exists d, eas_prefix M rho (true::tree_bits tag) d c.
Proof.
  intro H. apply (proj1 (eas_binary_shape M classic HM rho (tag::tags) a b c)) in H.
  destruct H as [d [Hd _]]. now exists d.
Qed.
Lemma eas_variable_head n c : eas_var_graph M n c ->
  exists d, eas_prefix M rho (true::tree_bits (Atom 0)) d c.
Proof.
  intro H. apply (proj1 (eas_variable_shape M classic HM rho n c)) in H.
  destruct H as [d [Hd _]]. now exists d.
Qed.
Lemma eas_formula_value_head kind a b c : eas_formula_value M kind a b c ->
  exists d, eas_prefix M rho (true::tree_bits (Atom (eas_h_formula_tag kind))) d c.
Proof.
  destruct kind; cbn [eas_formula_value eas_h_formula_tag].
  - exact (eas_binary_head (Atom 0) [] a b c).
  - exact (eas_binary_head (Atom 2) [Atom 0] a b c).
  - exact (eas_binary_head (Atom 4) [] a b c).
  - exact (eas_unary_head (Atom 5) [] a c).
  - exact (eas_unary_head (Atom 6) [] a c).
Qed.

Lemma eas_formula_extension_kind kind kind' a b a' b' x y l r o :
  eas_formula_value M kind a b x -> eas_formula_value M kind' a' b' y ->
  eas_concat_values M x l o -> eas_concat_values M y r o -> kind=kind'.
Proof.
  intros Hx Hy Hxl Hyr.
  destruct (eas_formula_value_head kind a b x Hx) as [u Hu],
    (eas_formula_value_head kind' a' b' y Hy) as [v Hv].
  destruct (eas_prefix_extend M classic HM rho (true::tree_bits (Atom (eas_h_formula_tag kind)))
      u x l o Hu Hxl) as [uu [_ Huu]],
    (eas_prefix_extend M classic HM rho (true::tree_bits (Atom (eas_h_formula_tag kind')))
      v y r o Hv Hyr) as [vv [_ Hvv]].
  pose proof (proj1 (eas_fixed_fork_prefix_unique M classic HM rho
    (Atom (eas_h_formula_tag kind)) (Atom (eas_h_formula_tag kind')) uu vv o Huu Hvv)) as E.
  destruct kind,kind'; reflexivity || discriminate E.
Qed.

Lemma eas_var_vh_extension n a x y l r o : eas_var_graph M n x ->
  eas_unary_graph M eap_vh_pattern a y -> eas_concat_values M x l o -> eas_concat_values M y r o -> False.
Proof.
  intros Hx Hy Hxl Hyr.
  pose proof (eas_tagged_heads_unique M classic HM rho (Atom 0) (Atom 2) [] [Atom 0]
    _ _ x y l r o (proj1 (eas_variable_shape M classic HM rho n x) Hx)
    (proj1 (eas_unary_shape M classic HM rho [Atom 2;Atom 0] a y) Hy) Hxl Hyr) as E.
  discriminate E.
Qed.

Lemma eas_formula_step_cases terms formulas c : eas_h_formula_step M terms formulas c ->
  exists kind a b, eas_formula_children M terms formulas kind a b c /\ eas_formula_value M kind a b c.
Proof.
  intros [H|[H|[H|[H|H]]]].
  - destruct H as (a & b & Ha & Hb & Hsa & Hsb & Hg). exists EAS_Eq,a,b. repeat split; assumption.
  - destruct H as (a & b & Ha & Hb & Hsa & Hsb & Hg). exists EAS_Mem,a,b. repeat split; assumption.
  - destruct H as (a & b & Ha & Hb & Hsa & Hsb & Hg). exists EAS_Imp,a,b. repeat split; assumption.
  - destruct H as (a & Ha & Hsa & Hg). exists EAS_Not,a,a. repeat split; assumption.
  - destruct H as (a & Ha & Hsa & Hg). exists EAS_All,a,a. repeat split; assumption.
Qed.

Lemma eas_term_step_compare cap1 cap2 W T1 F1 T2 F2 x y :
  (forall z, ~er_order M x z -> epr_types_property M cap1 cap2 W T1 F1 T2 F2 z) ->
  er_order M x cap1 -> er_order M y cap2 ->
  eas_h_term_step M T1 x -> eas_h_term_step M T2 y -> epr_compare M W x y.
Proof.
  intros IH Hxcap Hycap Hx Hy. destruct Hx as [[n [_ Hx]]|[a [Hxa [Ha Hx]]]],
    Hy as [[m [_ Hy]]|[b [Hyb [Hb Hy]]]].
  - exact (eas_variable_compare M classic HM rho W n m x y Hx Hy).
  - intros l r o Hl Hr Ho Hxl Hyr. exfalso. exact (eas_var_vh_extension n b x y l r o Hx Hy Hxl Hyr).
  - intros l r o Hl Hr Ho Hxl Hyr. exfalso. exact (eas_var_vh_extension m a y x r l o Hy Hx Hyr Hxl).
  - apply (eas_unary_compare M classic HM rho [Atom 2;Atom 0] W a b x y Hx Hy).
    exact (proj1 (IH a Hxa) (eas_strict_cap a x cap1 Hxa Hxcap) Ha
      b (eas_strict_cap b y cap2 Hyb Hycap) Hb).
Qed.

Lemma eas_formula_step_compare cap1 cap2 W T1 F1 T2 F2 x y :
  (forall z, ~er_order M x z -> epr_types_property M cap1 cap2 W T1 F1 T2 F2 z) ->
  er_order M x cap1 -> er_order M y cap2 ->
  eas_h_formula_step M T1 F1 x -> eas_h_formula_step M T2 F2 y -> epr_compare M W x y.
Proof.
  intros IH Hxcap Hycap Hx Hy.
  destruct (eas_formula_step_cases T1 F1 x Hx) as (kind & a & b & HC & HG),
    (eas_formula_step_cases T2 F2 y Hy) as (kind' & a' & b' & HC' & HG').
  intros l r o Hl Hr Ho Hxl Hyr.
  pose proof (eas_formula_extension_kind kind kind' a b a' b' x y l r o HG HG' Hxl Hyr) as E. subst kind'.
  destruct kind; cbn [eas_formula_children eas_formula_value] in HC, HC', HG, HG'.
  - destruct HC as [Hxa [Hxb [Ha Hb]]], HC' as [Hya [Hyb [Ha' Hb']]].
    exact (eas_binary_compare M classic HM rho [Atom 0] W a b a' b' x y HG HG'
      (proj1 (IH a Hxa) (eas_strict_cap a x cap1 Hxa Hxcap) Ha a' (eas_strict_cap a' y cap2 Hya Hycap) Ha')
      (proj1 (IH b Hxb) (eas_strict_cap b x cap1 Hxb Hxcap) Hb b' (eas_strict_cap b' y cap2 Hyb Hycap) Hb')
      l r o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa [Hxb [Ha Hb]]], HC' as [Hya [Hyb [Ha' Hb']]].
    exact (eas_binary_compare M classic HM rho [Atom 2;Atom 0] W a b a' b' x y HG HG'
      (proj1 (IH a Hxa) (eas_strict_cap a x cap1 Hxa Hxcap) Ha a' (eas_strict_cap a' y cap2 Hya Hycap) Ha')
      (proj1 (IH b Hxb) (eas_strict_cap b x cap1 Hxb Hxcap) Hb b' (eas_strict_cap b' y cap2 Hyb Hycap) Hb')
      l r o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa [Hxb [Ha Hb]]], HC' as [Hya [Hyb [Ha' Hb']]].
    exact (eas_binary_compare M classic HM rho [Atom 4] W a b a' b' x y HG HG'
      (proj2 (IH a Hxa) (eas_strict_cap a x cap1 Hxa Hxcap) Ha a' (eas_strict_cap a' y cap2 Hya Hycap) Ha')
      (proj2 (IH b Hxb) (eas_strict_cap b x cap1 Hxb Hxcap) Hb b' (eas_strict_cap b' y cap2 Hyb Hycap) Hb')
      l r o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa Ha], HC' as [Hya Ha'].
    exact (eas_unary_compare M classic HM rho [Atom 5] W a a' x y HG HG'
      (proj2 (IH a Hxa) (eas_strict_cap a x cap1 Hxa Hxcap) Ha a' (eas_strict_cap a' y cap2 Hya Hycap) Ha')
      l r o Hl Hr Ho Hxl Hyr).
  - destruct HC as [Hxa Ha], HC' as [Hya Ha'].
    exact (eas_unary_compare M classic HM rho [Atom 6] W a a' x y HG HG'
      (proj2 (IH a Hxa) (eas_strict_cap a x cap1 Hxa Hxcap) Ha a' (eas_strict_cap a' y cap2 Hya Hycap) Ha')
      l r o Hl Hr Ho Hxl Hyr).
Qed.

Theorem eas_closed_prefix_free cap1 cap2 W T1 F1 T2 F2 :
  eas_h_closed M cap1 T1 F1 -> eas_h_closed M cap2 T2 F2 ->
  forall x, epr_types_property M cap1 cap2 W T1 F1 T2 F2 x.
Proof.
  intros HC1 HC2. apply (ean_bounded_strong_induction M classic HM
    (epr_types_property M cap1 cap2 W T1 F1 T2 F2)
    (epr_types_definable M classic HM cap1 cap2 W T1 F1 T2 F2)).
  intros x IH. split; intros Hx Hsx y Hy Hsy.
  - exact (eas_term_step_compare cap1 cap2 W T1 F1 T2 F2 x y IH Hx Hy
      (eas_h_terms_closed M cap1 T1 F1 HC1 x Hx Hsx) (eas_h_terms_closed M cap2 T2 F2 HC2 y Hy Hsy)).
  - exact (eas_formula_step_compare cap1 cap2 W T1 F1 T2 F2 x y IH Hx Hy
      (eas_h_formulas_closed M cap1 T1 F1 HC1 x Hx Hsx) (eas_h_formulas_closed M cap2 T2 F2 HC2 y Hy Hsy)).
Qed.

End NativeParsing.
Print Assumptions eas_formula_extension_kind.
Print Assumptions eas_term_step_compare.
Print Assumptions eas_formula_step_compare.
Print Assumptions eas_closed_prefix_free.
