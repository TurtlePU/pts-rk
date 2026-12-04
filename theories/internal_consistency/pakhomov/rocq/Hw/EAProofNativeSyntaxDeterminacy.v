(** Concrete native parsing endpoints for the unchanged H constructor and
    grammar graphs.  Independent typed witnesses are sufficient. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec BitAccess
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeCodingSyntax
  EANativeEvalTactics EANativeTermAlgebra EAAckermannBits
  EAProofSyntaxPatterns EAProofSyntaxH EAProofSyntaxHConstructors
  EAProofNativeSyntaxValues EAProofNativeSyntaxPrefix EAProofNativeSyntaxFork
  EAProofNativeSyntaxExtension EAProofNativeSyntaxShapes EAProofNativeSyntaxPatterns
  EAProofNativeSyntaxTyped EAProofNativeSyntaxTyping EAProofNativeSyntaxParsing
  EAProofNativePrefixInduction EAProofNativeAtomsValues EAProofNativeAtomsBounds EAProofNativeAtomsPrefix.
Import ListNotations.
Unset Implicit Arguments.

Section NativeDeterminacy.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let rho0 := enc_values M [].

Theorem eas_h_typed_compare term_root W x y :
  eas_h_typed M term_root x -> eas_h_typed M term_root y -> epr_compare M W x y.
Proof.
  intros Hx Hy. destruct (eas_h_typed_diagram M classic HM term_root x Hx) as [T1 [F1 [HC1 Hsx]]],
    (eas_h_typed_diagram M classic HM term_root y Hy) as [T2 [F2 [HC2 Hsy]]].
  pose proof (eas_closed_prefix_free M classic HM x y W T1 F1 T2 F2 HC1 HC2 x) as H.
  destruct term_root; [apply (proj1 H)|apply (proj2 H)];
    solve [apply ean_order_reflexive; assumption | assumption].
Qed.

Theorem eas_h_typed_prefix_free term_root x y l r o :
  eas_h_typed M term_root x -> eas_h_typed M term_root y ->
  eas_concat_values M x l o -> eas_concat_values M y r o ->
  er_equality M x y /\ er_equality M l r.
Proof.
  intros Hx Hy Hxl Hyr. exact (eas_h_typed_compare term_root o x y Hx Hy l r o
    (eana_concat_right_bound M classic HM x l o Hxl) (eana_concat_right_bound M classic HM y r o Hyr)
    (ean_order_reflexive M classic HM o) Hxl Hyr).
Qed.

Lemma eas_tagged_equal_output rho tags P Q x y : er_equality M x y ->
  eas_tagged_values M rho tags P x -> eas_tagged_values M rho tags Q y ->
  exists a b, P a /\ Q b /\ er_equality M a b.
Proof.
  revert x y. induction tags as [|tag tags IH]; intros x y E Hx Hy.
  - exists x,y. auto.
  - destruct Hx as [a [Ha HP]], Hy as [b [Hb HQ]].
    apply (proj2 (eas_prefix_proper M classic HM rho (true::tree_bits tag) b x b y
      (er_eq_refl M A b) E)) in Hb.
    exact (IH a b (eas_prefix_cancel M classic HM rho (true::tree_bits tag) a b x Ha Hb) HP HQ).
Qed.

Theorem eas_h_binary_typed_injective term_root tags a b a' b' c :
  eas_h_typed M term_root a -> eas_h_typed M term_root a' ->
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a b c ->
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a' b' c ->
  er_equality M a a' /\ er_equality M b b'.
Proof.
  intros Ha Ha' H H'. apply (proj1 (eas_binary_shape M classic HM rho0 tags a b c)) in H.
  apply (proj1 (eas_binary_shape M classic HM rho0 tags a' b' c)) in H'.
  destruct (eas_tagged_equal_output rho0 tags _ _ c c (er_eq_refl M A c) H H')
    as (p & q & Hp & Hq & Epq).
  apply (proj2 (eas_fork_values_proper M classic HM a' b' p a' b' q
    (er_eq_refl M A a') (er_eq_refl M A b') Epq)) in Hq.
  destruct (eas_fork_split M classic HM rho0 a b p Hp) as [u [Hu Hup]],
    (eas_fork_split M classic HM rho0 a' b' p Hq) as [v [Hv Hvp]].
  apply (proj2 (eas_concat_values_proper M classic HM a' b' u a' b' v
    (er_eq_refl M A a') (er_eq_refl M A b')
    (eas_prefix_cancel M classic HM rho0 [true] u v p Hup Hvp))) in Hv.
  exact (eas_h_typed_prefix_free term_root a a' b b' u Ha Ha' Hu Hv).
Qed.

Theorem eas_h_eq_injective_values a b a' b' c :
  eas_h_typed M true a -> eas_h_typed M true a' ->
  eas_binary_graph M eap_eq_pattern a b c -> eas_binary_graph M eap_eq_pattern a' b' c ->
  er_equality M a a' /\ er_equality M b b'.
Proof. exact (eas_h_binary_typed_injective true [Atom 0] a b a' b' c). Qed.
Theorem eas_h_mem_injective_values a b a' b' c :
  eas_h_typed M true a -> eas_h_typed M true a' ->
  eas_binary_graph M eap_mem_pattern a b c -> eas_binary_graph M eap_mem_pattern a' b' c ->
  er_equality M a a' /\ er_equality M b b'.
Proof. exact (eas_h_binary_typed_injective true [Atom 2;Atom 0] a b a' b' c). Qed.
Theorem eas_h_imp_injective_values a b a' b' c :
  eas_h_typed M false a -> eas_h_typed M false a' ->
  eas_binary_graph M eap_imp_pattern a b c -> eas_binary_graph M eap_imp_pattern a' b' c ->
  er_equality M a a' /\ er_equality M b b'.
Proof. exact (eas_h_binary_typed_injective false [Atom 4] a b a' b' c). Qed.

Theorem eas_h_var_injective_values n m c : eas_var_graph M n c -> eas_var_graph M m c -> er_equality M n m.
Proof.
  intros H H'. apply (proj1 (eas_variable_shape M classic HM rho0 n c)) in H.
  apply (proj1 (eas_variable_shape M classic HM rho0 m c)) in H'.
  destruct (eas_tagged_equal_output rho0 [Atom 0] _ _ c c (er_eq_refl M A c) H H')
    as (p & q & Hp & Hq & Epq).
  apply (proj2 (eana_atom_proper M classic HM m p m q (er_eq_refl M A m) Epq)) in Hq.
  exact (eana_atom_injective M classic HM n m p Hp Hq).
Qed.

Theorem eas_h_binary_injective_denote rho term_root tags a b a' b' c :
  er_formula_denote M rho (eap_h_diagram_formula term_root a) ->
  er_formula_denote M rho (eap_h_diagram_formula term_root a') ->
  er_formula_denote M rho (eap_binary_formula (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a b c) ->
  er_formula_denote M rho (eap_binary_formula (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a' b' c) ->
  ent_equal M A rho a a' /\ ent_equal M A rho b b'.
Proof.
  intros Ha Ha' H H'. destruct (er_term_total M A rho a) as [av Hav],
    (er_term_total M A rho b) as [bv Hbv], (er_term_total M A rho a') as [av' Hav'],
    (er_term_total M A rho b') as [bv' Hbv'], (er_term_total M A rho c) as [cv Hcv].
  apply (proj1 (eas_h_typed_denote M classic HM rho term_root a av Hav)) in Ha.
  apply (proj1 (eas_h_typed_denote M classic HM rho term_root a' av' Hav')) in Ha'.
  apply (proj1 (eas_binary_graph_denote M classic HM rho _ a b c av bv cv Hav Hbv Hcv)) in H.
  apply (proj1 (eas_binary_graph_denote M classic HM rho _ a' b' c av' bv' cv Hav' Hbv' Hcv)) in H'.
  destruct (eas_h_binary_typed_injective term_root tags av bv av' bv' cv Ha Ha' H H') as [Ea Eb]. split.
  - exact (proj2 (er_eq_values M A rho a a' av av' Hav Hav') Ea).
  - exact (proj2 (er_eq_values M A rho b b' bv bv' Hbv Hbv') Eb).
Qed.

Theorem eas_h_eq_injective rho a b a' b' c :
  er_formula_denote M rho (eap_h_term_graph a) -> er_formula_denote M rho (eap_h_term_graph a') ->
  er_formula_denote M rho (eap_h_eq_formula a b c) -> er_formula_denote M rho (eap_h_eq_formula a' b' c) ->
  ent_equal M A rho a a' /\ ent_equal M A rho b b'.
Proof. exact (eas_h_binary_injective_denote rho true [Atom 0] a b a' b' c). Qed.
Theorem eas_h_mem_injective rho a b a' b' c :
  er_formula_denote M rho (eap_h_term_graph a) -> er_formula_denote M rho (eap_h_term_graph a') ->
  er_formula_denote M rho (eap_h_mem_formula a b c) -> er_formula_denote M rho (eap_h_mem_formula a' b' c) ->
  ent_equal M A rho a a' /\ ent_equal M A rho b b'.
Proof. exact (eas_h_binary_injective_denote rho true [Atom 2;Atom 0] a b a' b' c). Qed.
Theorem eas_h_imp_injective rho a b a' b' c :
  er_formula_denote M rho (eap_h_formula_graph a) -> er_formula_denote M rho (eap_h_formula_graph a') ->
  er_formula_denote M rho (eap_h_imp_formula a b c) -> er_formula_denote M rho (eap_h_imp_formula a' b' c) ->
  ent_equal M A rho a a' /\ ent_equal M A rho b b'.
Proof. exact (eas_h_binary_injective_denote rho false [Atom 4] a b a' b' c). Qed.

End NativeDeterminacy.
Print Assumptions eas_h_typed_prefix_free.
Print Assumptions eas_h_eq_injective_values.
Print Assumptions eas_h_mem_injective_values.
Print Assumptions eas_h_imp_injective_values.
Print Assumptions eas_h_var_injective_values.
Print Assumptions eas_h_eq_injective.
Print Assumptions eas_h_mem_injective.
Print Assumptions eas_h_imp_injective.
