(** Native typed-source views of every formula transformation row.  The
    mixed parsing theorems justify source children before H typing is used. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeSyntaxViews
  EAProofNativeSyntaxTags EAProofNativeSyntaxShapes EAProofNativeSyntaxParsing
  EAProofNativeSyntaxDeterminacy EAProofNativeContextPatterns EAProofNativeTransformValues
  EAProofNativeTransformGraph EAProofNativeTransformFormula EAProofNativeTransformSource
  EAProofNativeTransformFormulaPrefix EAProofNativeTransformTermViews.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_h_source_children M kind a b := match kind with
  | EAS_Eq | EAS_Mem => eas_h_typed M true a /\ eas_h_typed M true b
  | EAS_Imp => eas_h_typed M false a /\ eas_h_typed M false b
  | EAS_Not | EAS_All => eas_h_typed M false a end.
Definition eant_h_formula_binary M terms p R r d table C x y := exists a b u v,
  er_order M a C /\ er_order M b C /\ er_order M u C /\ er_order M v C /\
  eas_h_typed M terms a /\ eas_h_typed M terms u /\
  eas_binary_graph M p a u x /\ eas_binary_graph M p b v y /\
  eant_formula_child M terms R r d table C a b /\ eant_formula_child M terms R r d table C u v.
Definition eant_h_formula_unary M binder p table C d x y := exists a b,
  er_order M a C /\ er_order M b C /\ eas_h_typed M false a /\
  eas_unary_graph M p a x /\ eas_unary_graph M p b y /\ eant_next_selected M binder table C d a b.
Definition eant_h_formula_row M R r d table C x y :=
  eant_h_formula_binary M true eap_eq_pattern R r d table C x y \/
  eant_h_formula_binary M true eap_mem_pattern R r d table C x y \/
  eant_h_formula_binary M false eap_imp_pattern R r d table C x y \/
  eant_h_formula_unary M false eap_not_pattern table C d x y \/
  eant_h_formula_unary M true eap_all_pattern table C d x y.

Section NativeFormulaViews.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let rho := enc_values M [].

Lemma eant_h_source_cases x : eas_h_typed M false x ->
  exists kind a b, eas_formula_value M kind a b x /\ eant_h_source_children M kind a b.
Proof.
  intro H. destruct (eas_h_formula_view M classic HM x H) as [Hc|[Hc|[Hc|[Hc|Hc]]]].
  - destruct Hc as (a & b & Ha & Hb & Hta & Htb & HG). exists EAS_Eq,a,b. split; [exact HG|]. split; assumption.
  - destruct Hc as (a & b & Ha & Hb & Hta & Htb & HG). exists EAS_Mem,a,b. split; [exact HG|]. split; assumption.
  - destruct Hc as (a & b & Ha & Hb & Hta & Htb & HG). exists EAS_Imp,a,b. split; [exact HG|]. split; assumption.
  - destruct Hc as (a & Ha & Hta & HG). exists EAS_Not,a,a. split; assumption.
  - destruct Hc as (a & Ha & Hta & HG). exists EAS_All,a,a. split; assumption.
Qed.

Lemma eant_formula_same_code kind kind' a b a' b' c :
  eas_formula_value M kind a b c -> eas_formula_value M kind' a' b' c -> kind=kind'.
Proof.
  intros H H'. pose proof (eant_heads_same_code M classic HM
    (Atom (eas_h_formula_tag kind)) (Atom (eas_h_formula_tag kind')) c
    (eas_formula_value_head M classic HM kind a b c H)
    (eas_formula_value_head M classic HM kind' a' b' c H')) as E.
  destruct kind,kind'; reflexivity || discriminate E.
Qed.

Lemma eant_unary_injective_values tags a b c :
  eas_unary_graph M (eas_tagged_pattern tags (EAPCode 0)) a c ->
  eas_unary_graph M (eas_tagged_pattern tags (EAPCode 0)) b c -> er_equality M a b.
Proof.
  intros H H'. apply (proj1 (eas_unary_shape M classic HM rho tags a c)) in H.
  apply (proj1 (eas_unary_shape M classic HM rho tags b c)) in H'.
  destruct (eas_tagged_equal_output M classic HM rho tags _ _ c c (er_eq_refl M A c) H H')
    as (u & v & Hua & Hvb & Euv).
  exact (er_eq_trans M A a u b (er_eq_sym M A u a Hua) (er_eq_trans M A u v b Euv Hvb)).
Qed.

Theorem eant_typed_formula_step R r d table C x y :
  eas_h_typed M false x -> eant_formula_closed M R r table C -> er_order M d C ->
  eant_formula_step M R r d table C x y -> eant_h_formula_row M R r d table C x y.
Proof.
  intros Htyped HC Hd H.
  destruct (eant_h_source_cases x Htyped) as (kind & a0 & b0 & HG & Hchildren).
  destruct H as [H|[H|[H|[H|H]]]].
  - destruct H as (a & b & u & v & Ha & Hb & Hu & Hv & Hsource & Htarget & Hleft & Hright).
    pose proof (eant_formula_same_code kind EAS_Eq a0 b0 a u x HG Hsource) as E. subst kind.
    destruct Hchildren as [Ha0 Hb0].
    destruct (eant_term_binary_sources_injective M classic HM [Atom 0] R r d a0 b0 a u b x Ha0 Hleft HG Hsource) as [Ea Eu].
    left. exists a,b,u,v. do 4 (split; [assumption|]). split.
    + exact (proj1 (eas_h_typed_proper M HM true a0 a Ea) Ha0).
    + split; [exact (proj1 (eas_h_typed_proper M HM true b0 u Eu) Hb0)|]. auto.
  - destruct H as (a & b & u & v & Ha & Hb & Hu & Hv & Hsource & Htarget & Hleft & Hright).
    pose proof (eant_formula_same_code kind EAS_Mem a0 b0 a u x HG Hsource) as E. subst kind.
    destruct Hchildren as [Ha0 Hb0].
    destruct (eant_term_binary_sources_injective M classic HM [Atom 2;Atom 0] R r d a0 b0 a u b x Ha0 Hleft HG Hsource) as [Ea Eu].
    right; left. exists a,b,u,v. do 4 (split; [assumption|]). split.
    + exact (proj1 (eas_h_typed_proper M HM true a0 a Ea) Ha0).
    + split; [exact (proj1 (eas_h_typed_proper M HM true b0 u Eu) Hb0)|]. auto.
  - destruct H as (a & b & u & v & Ha & Hb & Hu & Hv & Hsource & Htarget & Hleft & Hright).
    pose proof (eant_formula_same_code kind EAS_Imp a0 b0 a u x HG Hsource) as E. subst kind.
    destruct Hchildren as [Ha0 Hb0].
    destruct (eant_formula_binary_sources_injective M classic HM [Atom 4] C table R r d a0 b0 a u b x
      Ha0 HC Hd Ha Hb Hleft HG Hsource) as [Ea Eu].
    right; right; left. exists a,b,u,v. do 4 (split; [assumption|]). split.
    + exact (proj1 (eas_h_typed_proper M HM false a0 a Ea) Ha0).
    + split; [exact (proj1 (eas_h_typed_proper M HM false b0 u Eu) Hb0)|]. auto.
  - destruct H as (a & b & Ha & Hb & Hsource & Htarget & Hnext).
    pose proof (eant_formula_same_code kind EAS_Not a0 b0 a a x HG Hsource) as E. subst kind.
    pose proof (eant_unary_injective_values [Atom 5] a0 a x HG Hsource) as Ea.
    right; right; right; left. exists a,b. split; [exact Ha|]. split; [exact Hb|]. split.
    + exact (proj1 (eas_h_typed_proper M HM false a0 a Ea) Hchildren).
    + auto.
  - destruct H as (a & b & Ha & Hb & Hsource & Htarget & Hnext).
    pose proof (eant_formula_same_code kind EAS_All a0 b0 a a x HG Hsource) as E. subst kind.
    pose proof (eant_unary_injective_values [Atom 6] a0 a x HG Hsource) as Ea.
    right; right; right; right. exists a,b. split; [exact Ha|]. split; [exact Hb|]. split.
    + exact (proj1 (eas_h_typed_proper M HM false a0 a Ea) Hchildren).
    + auto.
Qed.

End NativeFormulaViews.
Print Assumptions eant_typed_formula_step.
