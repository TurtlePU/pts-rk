(** Source views and typed-versus-raw split alignment for transformation
    tables.  Only parsing facts already proved from bounded diagrams are used. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingSyntax EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofNativeAtomsBounds EAProofNativeSyntaxValues EAProofNativeSyntaxPrefix
  EAProofNativeSyntaxFork EAProofNativeSyntaxExtension EAProofNativeSyntaxShapes
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeSyntaxTags
  EAProofNativeSyntaxParsing EAProofNativeSyntaxDeterminacy EAProofNativePrefixInduction
  EAProofNativeTransformValues EAProofNativeTransformGraph EAProofNativeTransformFormula
  EAProofNativeTransformPrefix.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_formula_sources M R r d table C kind a b := match kind with
  | EAS_Eq | EAS_Mem => exists a' b', er_order M a C /\ er_order M a' C /\
      er_order M b C /\ er_order M b' C /\
      eant_term_transform M R r d a a' /\ eant_term_transform M R r d b b'
  | EAS_Imp => exists a' b', er_order M a C /\ er_order M a' C /\
      er_order M b C /\ er_order M b' C /\
      eant_selected3 M table C d a a' /\ eant_selected3 M table C d b b'
  | EAS_Not | EAS_All => exists a' next, er_order M a C /\ er_order M a' C /\
      eant_next M (match kind with EAS_All => true | _ => false end) d next /\
      er_order M next C /\ eant_selected3 M table C next a a'
  end.

Section TransformSource.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let rho := enc_values M [].

Theorem eant_formula_source_cases R r d table C x y : eant_formula_step M R r d table C x y ->
  exists kind a b, eas_formula_value M kind a b x /\ eant_formula_sources M R r d table C kind a b.
Proof.
  intros [H|[H|[H|[H|H]]]].
  - destruct H as (a & a' & b & b' & Ha & Ha' & Hb & Hb' & Hsource & Htarget & Hleft & Hright).
    exists EAS_Eq,a,b. split; [exact Hsource|]. exists a',b'. do 4 (split; [assumption|]). auto.
  - destruct H as (a & a' & b & b' & Ha & Ha' & Hb & Hb' & Hsource & Htarget & Hleft & Hright).
    exists EAS_Mem,a,b. split; [exact Hsource|]. exists a',b'. do 4 (split; [assumption|]). auto.
  - destruct H as (a & a' & b & b' & Ha & Ha' & Hb & Hb' & Hsource & Htarget & Hleft & Hright).
    exists EAS_Imp,a,b. split; [exact Hsource|]. exists a',b'. do 4 (split; [assumption|]). auto.
  - destruct H as (a & a' & Ha & Ha' & Hsource & Htarget & next & Hnext & HnextC & Hselected).
    exists EAS_Not,a,a. split; [exact Hsource|]. exists a',next. do 4 (split; [assumption|]). exact Hselected.
  - destruct H as (a & a' & Ha & Ha' & Hsource & Htarget & next & Hnext & HnextC & Hselected).
    exists EAS_All,a,a. split; [exact Hsource|]. exists a',next. do 4 (split; [assumption|]). exact Hselected.
Qed.

Theorem eant_binary_injective_by_compare tags a b a' b' c :
  (forall W, epr_compare M W a a') ->
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a b c ->
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a' b' c ->
  er_equality M a a' /\ er_equality M b b'.
Proof.
  intros Hcompare H H'. apply (proj1 (eas_binary_shape M classic HM rho tags a b c)) in H.
  apply (proj1 (eas_binary_shape M classic HM rho tags a' b' c)) in H'.
  destruct (eas_tagged_equal_output M classic HM rho tags _ _ c c (er_eq_refl M A c) H H')
    as (p & q & Hp & Hq & Epq).
  apply (proj2 (eas_fork_values_proper M classic HM a' b' p a' b' q
    (er_eq_refl M A a') (er_eq_refl M A b') Epq)) in Hq.
  destruct (eas_fork_split M classic HM rho a b p Hp) as [u [Hu Hup]],
    (eas_fork_split M classic HM rho a' b' p Hq) as [v [Hv Hvp]].
  apply (proj2 (eas_concat_values_proper M classic HM a' b' u a' b' v
    (er_eq_refl M A a') (er_eq_refl M A b') (eas_prefix_cancel M classic HM rho [true] u v p Hup Hvp))) in Hv.
  exact (Hcompare u b b' u (eana_concat_right_bound M classic HM a b u Hu)
    (eana_concat_right_bound M classic HM a' b' u Hv) (ean_order_reflexive M classic HM u) Hu Hv).
Qed.

Theorem eant_term_binary_sources_injective tags R r d a b a' b' out c :
  eas_h_typed M true a -> eant_term_transform M R r d a' out ->
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a b c ->
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a' b' c ->
  er_equality M a a' /\ er_equality M b b'.
Proof.
  intros Ha Htransform. apply eant_binary_injective_by_compare. intro W.
  exact (eant_term_source_compare M classic HM W R r d a a' out Ha Htransform).
Qed.

End TransformSource.
Print Assumptions eant_formula_source_cases.
Print Assumptions eant_binary_injective_by_compare.
Print Assumptions eant_term_binary_sources_injective.
