(** Target-child typing recovered from an accepted H output.  Prefix
    freedom, rather than a restriction on replacement symbols, fixes the
    literal binary split selected by the transformation diagram. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EAProofSyntaxHConstructors EAProofNativeSyntaxPatterns EAProofNativeSyntaxShapes EAProofNativeSyntaxTags
  EAProofNativeSyntaxTyping EAProofNativeSyntaxParsing EAProofNativeContextPatterns
  EAProofNativePrefixInduction EAProofNativeTransformValues EAProofNativeTransformGraph
  EAProofNativeTransformFormula EAProofNativeTransformSource EAProofNativeTransformFormulaViews
  EAProofNativeTransformFormulaTargetPrefix.
Import ListNotations.
Unset Implicit Arguments.

Section TargetTyping.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Variable R : formula.
Variable replacement : er_carrier M.
Hypothesis Hterms : forall W depth x source out, eas_h_typed M true x ->
  eant_term_transform M R replacement depth source out -> epr_compare M W x out.

Theorem eant_atomic_targets_typed (membership : bool) depth source a b code :
  eas_h_typed M false code ->
  eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) a b code ->
  eant_term_transform M R replacement depth source a ->
  eas_h_typed M true a /\ eas_h_typed M true b.
Proof.
  intros Htyped HG Htransform.
  destruct (eant_h_source_cases M classic HM code Htyped) as (kind & a0 & b0 & HG0 & Hchildren).
  destruct membership.
  - pose proof (eant_formula_same_code M classic HM kind EAS_Mem a0 b0 a b code HG0 HG) as E. subst kind.
    destruct Hchildren as [Ha0 Hb0].
    destruct (eant_binary_injective_by_compare M classic HM [Atom 2;Atom 0] a0 b0 a b code
      (fun W => Hterms W depth a0 source a Ha0 Htransform) HG0 HG) as [Ea Eb].
    split; [exact (proj1 (eas_h_typed_proper M HM true a0 a Ea) Ha0)
      |exact (proj1 (eas_h_typed_proper M HM true b0 b Eb) Hb0)].
  - pose proof (eant_formula_same_code M classic HM kind EAS_Eq a0 b0 a b code HG0 HG) as E. subst kind.
    destruct Hchildren as [Ha0 Hb0].
    destruct (eant_binary_injective_by_compare M classic HM [Atom 0] a0 b0 a b code
      (fun W => Hterms W depth a0 source a Ha0 Htransform) HG0 HG) as [Ea Eb].
    split; [exact (proj1 (eas_h_typed_proper M HM true a0 a Ea) Ha0)
      |exact (proj1 (eas_h_typed_proper M HM true b0 b Eb) Hb0)].
Qed.

Theorem eant_imp_targets_typed C table depth source a b code :
  eas_h_typed M false code -> eant_formula_closed M R replacement table C ->
  er_order M depth C -> er_order M source C -> er_order M a C ->
  eant_selected3 M table C depth source a -> eas_binary_graph M eap_imp_pattern a b code ->
  eas_h_typed M false a /\ eas_h_typed M false b.
Proof.
  intros Htyped HC Hd Hsource Ha Hsel HG.
  destruct (eant_h_source_cases M classic HM code Htyped) as (kind & a0 & b0 & HG0 & Hchildren).
  pose proof (eant_formula_same_code M classic HM kind EAS_Imp a0 b0 a b code HG0 HG) as E. subst kind.
  destruct Hchildren as [Ha0 Hb0].
  destruct (eant_formula_binary_targets_injective M classic HM R replacement Hterms
    [Atom 4] C table depth a0 b0 a b source code Ha0 HC Hd Hsource Ha Hsel HG0 HG) as [Ea Eb].
  split; [exact (proj1 (eas_h_typed_proper M HM false a0 a Ea) Ha0)
    |exact (proj1 (eas_h_typed_proper M HM false b0 b Eb) Hb0)].
Qed.

Theorem eant_not_target_typed child code : eas_h_typed M false code ->
  eas_unary_graph M eap_not_pattern child code -> eas_h_typed M false child.
Proof.
  intros Htyped HG.
  destruct (eant_h_source_cases M classic HM code Htyped) as (kind & a0 & b0 & HG0 & Hchildren).
  pose proof (eant_formula_same_code M classic HM kind EAS_Not a0 b0 child child code HG0 HG) as E. subst kind.
  exact (proj1 (eas_h_typed_proper M HM false a0 child
    (eant_unary_injective_values M classic HM [Atom 5] a0 child code HG0 HG)) Hchildren).
Qed.

Theorem eant_all_target_typed child code : eas_h_typed M false code ->
  eas_unary_graph M eap_all_pattern child code -> eas_h_typed M false child.
Proof.
  intros Htyped HG.
  destruct (eant_h_source_cases M classic HM code Htyped) as (kind & a0 & b0 & HG0 & Hchildren).
  pose proof (eant_formula_same_code M classic HM kind EAS_All a0 b0 child child code HG0 HG) as E. subst kind.
  exact (proj1 (eas_h_typed_proper M HM false a0 child
    (eant_unary_injective_values M classic HM [Atom 6] a0 child code HG0 HG)) Hchildren).
Qed.

End TargetTyping.
Print Assumptions eant_atomic_targets_typed.
Print Assumptions eant_imp_targets_typed.
Print Assumptions eant_not_target_typed.
Print Assumptions eant_all_target_typed.
