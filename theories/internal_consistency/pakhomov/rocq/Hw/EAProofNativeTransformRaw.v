(** Native raw-term headers used by the literal transform.  Atom prefix
    freedom makes the arbitrary-symbol unary constructor unambiguous. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec BitAccess EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativeCodingSyntax EANativeEvalTactics
  EAAckermannNumerals EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofSyntaxTransformConstructors
  EAProofNativeAtomsValues EAProofNativeAtomsPrefix EAProofNativeSyntaxValues
  EAProofNativeSyntaxPrefix EAProofNativeSyntaxFork EAProofNativeSyntaxExtension
  EAProofNativeSyntaxShapes EAProofNativeSyntaxPatterns EAProofNativeSyntaxCompare
  EAProofNativePrefixInduction EAProofNativeTransformValues.
Import ListNotations.
Unset Implicit Arguments.

Section NativeRawTransform.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let rho := enc_values M [].

Lemma eant_var_value a b n c : eant_pvalue M eap_var_pattern a b n c <-> eas_var_graph M n c.
Proof.
  unfold eant_pvalue. change (eas_pattern_values M (eas_tagged_pattern [Atom 0] (EAPNatural 0))
    (fun i => match i with O => a | _ => b end) (fun _ => n) c <-> eas_var_graph M n c).
  rewrite (eas_pattern_values_tags M classic HM rho [Atom 0] (EAPNatural 0)
    (fun i => match i with O => a | _ => b end) (fun _ => n) c).
  symmetry. exact (eas_variable_shape M classic HM rho n c).
Qed.

Theorem eant_fn1_shape f a c : eant_pvalue M eapt_fn1_pattern a (er_default M) f c <->
  exists atom tail, eas_prefix M rho (true::tree_bits (Atom 2)) tail c /\
    eana_atom M f atom /\ eas_fork_values M atom a tail.
Proof.
  unfold eant_pvalue, eapt_fn1_pattern.
  rewrite (eas_pattern_values_header M classic HM rho (Atom 2) (EAPFork (EAPNatural 0) (EAPCode 0))
    (fun i => match i with O => a | _ => er_default M end) (fun _ => f) c).
  assert (E : forall tail, eas_pattern_values M (EAPFork (EAPNatural 0) (EAPCode 0))
    (fun i => match i with O => a | _ => er_default M end) (fun _ => f) tail <->
    exists atom, eana_atom M f atom /\ eas_fork_values M atom a tail).
  { intro tail. cbn [eas_pattern_values]. split.
    - intros (atom & child & Ha & Hb & Hfork & Hatom & Echild). exists atom. split; [exact Hatom|].
      exact (proj1 (eas_fork_values_proper M classic HM atom child tail atom a tail
        (er_eq_refl M A atom) Echild (er_eq_refl M A tail)) Hfork).
    - intros [atom [Hatom Hfork]]. destruct (eas_fork_values_bounds M classic HM atom a tail Hfork) as [Ha Hb].
      exists atom,a. split; [exact Ha|]. split; [exact Hb|]. split; [exact Hfork|]. split; [exact Hatom|apply er_eq_refl,A]. }
  setoid_rewrite E. split.
  - intros [tail [Htail [atom Hatom]]]. exists atom,tail. auto.
  - intros [atom [tail [Htail Hatom]]]. exists tail. split; [exact Htail|]. now exists atom.
Qed.

Lemma eant_fn0_head f c : eant_pvalue M eapt_fn0_pattern (er_default M) (er_default M) f c ->
  exists tail, eas_prefix M rho (true::tree_bits (Atom 1)) tail c.
Proof.
  intro H. apply (proj1 (eas_pattern_values_header M classic HM rho (Atom 1) (EAPNatural 0)
    (fun _ => er_default M) (fun _ => f) c)) in H. destruct H as [tail [Htail _]]. now exists tail.
Qed.
Lemma eant_fn2_head f a b c : eant_pvalue M eapt_fn2_pattern a b f c ->
  exists tail, eas_prefix M rho (true::tree_bits (Atom 3)) tail c.
Proof.
  intro H. apply (proj1 (eas_pattern_values_header M classic HM rho (Atom 3)
    (EAPFork (EAPNatural 0) (EAPFork (EAPCode 0) (EAPCode 1)))
    (fun i => match i with O => a | _ => b end) (fun _ => f) c)) in H.
  destruct H as [tail [Htail _]]. now exists tail.
Qed.

Theorem eant_vh_raw z a c : er_zero M z -> eas_unary_graph M eap_vh_pattern a c ->
  eant_pvalue M eapt_fn1_pattern a (er_default M) z c.
Proof.
  intros Hz H. apply (proj1 (eas_unary_shape M classic HM rho [Atom 2;Atom 0] a c)) in H.
  destruct H as [tail [Htail [child [Hchild Echild]]]].
  apply (proj1 (eas_prefix_proper M classic HM rho (true::tree_bits (Atom 0)) child tail a tail
    Echild (er_eq_refl M A tail))) in Hchild.
  destruct (er_term_total M A rho (eap_literal (word_code (tree_bits (Atom 0))))) as [atom Hatom].
  apply (proj2 (eant_fn1_shape z a c)). exists atom,tail. split; [exact Htail|]. split.
  - left. split; [exact Hz|]. exact (proj1 (eana_literal_denote M HM rho (word_code (tree_bits (Atom 0))) atom) Hatom).
  - exact (proj2 (eas_fork_values_fixed_prefix M classic HM rho (tree_bits (Atom 0)) atom a tail Hatom) Hchild).
Qed.

Theorem eant_fn1_compare W f g a b x y :
  eant_pvalue M eapt_fn1_pattern a (er_default M) f x ->
  eant_pvalue M eapt_fn1_pattern b (er_default M) g y ->
  epr_compare M W a b -> epr_compare M W x y.
Proof.
  intros Hx Hy IH l r o Hl Hr Ho Hxl Hyr.
  apply eant_fn1_shape in Hx as (atom & tail & Htail & Hatom & Hfork).
  apply eant_fn1_shape in Hy as (atom' & tail' & Htail' & Hatom' & Hfork').
  destruct (eas_prefix_extend M classic HM rho (true::tree_bits (Atom 2)) tail x l o Htail Hxl) as [z [Hz Hpz]],
    (eas_prefix_extend M classic HM rho (true::tree_bits (Atom 2)) tail' y r o Htail' Hyr) as [z' [Hz' Hpz']].
  apply (proj2 (eas_concat_values_proper M classic HM tail' r z tail' r z'
    (er_eq_refl M A tail') (er_eq_refl M A r)
    (eas_prefix_cancel M classic HM rho (true::tree_bits (Atom 2)) z z' o Hpz Hpz'))) in Hz'.
  destruct (eas_fork_extensions M classic HM rho atom a tail atom' b tail' l r z Hfork Hfork' Hz Hz')
    as (sl & sr & u & Hal & Hbr & Hasl & Hasr & Huz & Hslu & Hsru).
  destruct (eana_atom_prefix_unique M classic HM f atom g atom' sl sr u Hatom Hatom' Hasl Hasr) as [_ [_ E]].
  apply (proj2 (eas_concat_values_proper M classic HM b r sl b r sr
    (er_eq_refl M A b) (er_eq_refl M A r) E)) in Hbr.
  assert (Hsl : er_order M sl W) by (exact (ean_order_transitive M classic HM sl u W Hslu
    (ean_order_transitive M classic HM u z W Huz
      (ean_order_transitive M classic HM z o W (eas_prefix_suffix_bound M classic HM rho (true::tree_bits (Atom 2)) z o Hpz) Ho)))).
  destruct (IH l r sl Hl Hr Hsl Hal Hbr) as [_ Elr].
  split; [exact (eas_same_suffix M classic HM x y l r o Hxl Hyr Elr)|exact Elr].
Qed.

Theorem eant_fn1_injective f g a b c :
  eant_pvalue M eapt_fn1_pattern a (er_default M) f c ->
  eant_pvalue M eapt_fn1_pattern b (er_default M) g c -> er_equality M f g /\ er_equality M a b.
Proof.
  intros H H'. apply eant_fn1_shape in H as (atom & tail & Htail & Hatom & Hfork).
  apply eant_fn1_shape in H' as (atom' & tail' & Htail' & Hatom' & Hfork').
  pose proof (eas_prefix_cancel M classic HM rho (true::tree_bits (Atom 2)) tail tail' c Htail Htail') as E.
  apply (proj2 (eas_fork_values_proper M classic HM atom' b tail atom' b tail'
    (er_eq_refl M A atom') (er_eq_refl M A b) E)) in Hfork'.
  destruct (eas_fork_split M classic HM rho atom a tail Hfork) as [u [Hu Hpu]],
    (eas_fork_split M classic HM rho atom' b tail Hfork') as [v [Hv Hpv]].
  apply (proj2 (eas_concat_values_proper M classic HM atom' b u atom' b v
    (er_eq_refl M A atom') (er_eq_refl M A b) (eas_prefix_cancel M classic HM rho [true] u v tail Hpu Hpv))) in Hv.
  destruct (eana_atom_prefix_unique M classic HM f atom g atom' a b u Hatom Hatom' Hu Hv) as [Efg [_ Eab]]. auto.
Qed.

End NativeRawTransform.
Print Assumptions eant_fn1_shape.
Print Assumptions eant_vh_raw.
Print Assumptions eant_fn1_compare.
Print Assumptions eant_fn1_injective.
