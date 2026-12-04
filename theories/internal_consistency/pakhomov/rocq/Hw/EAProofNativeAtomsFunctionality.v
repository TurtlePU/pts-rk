(** Native output functionality of supplied Atom encodings.  Equality of
    payloads synchronizes the binary digits; the explicit Delta0 invariant
    then synchronizes both code traces, including at nonstandard indices. *)
From Stdlib Require Import Lists.List Lia.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EANativeFieldSemantics EANativeFields EANativeOrder
  EANativeRelationTrace EAAckermannNumerals EAProofNativeSyntaxPrefix EAProofNativeSyntaxExtension
  EAProofNativeAtomsValues EAProofNativeAtomsInduction EAProofNativeAtomsPrefixHelpers
  EAProofNativeAtomsDigits EAProofNativeAtomsFunctionalitySyntax.
Import ListNotations.
Unset Implicit Arguments.

Section AtomFunctionality.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eana_prefix_output_unique bits input c d :
  eana_prefix M bits input c -> eana_prefix M bits input d -> er_equality M c d.
Proof.
  rewrite <- !(eana_prefix_denote M HM (fun _ => input)).
  exact (eas_prefix_output_unique M classic HM (fun _ => input) bits input c d).
Qed.

Lemma eana_output_initial payload codes width bound k n c o two :
  eana_trace M payload codes width bound k n c ->
  eaa_index_value M 1 o -> eaa_index_value M 2 two ->
  eana_output M payload codes width k o two.
Proof.
  intros HT Ho Htwo j Hj m Hm d Hd Hfm Hfd E.
  destruct (eana_trace_node M classic HM payload codes width bound k n c j m d HT Hj Hfm Hfd)
    as [[Hom Htd]|(sj & mm & dd & Hsj & Hsjk & Hfmm & Hfdd & HS)].
  - exact (eana_index_unique M HM 2 two d Htwo Htd).
  - exfalso. apply (eana_step_not_small M classic HM 1 m d mm dd ltac:(lia)); [|exact HS].
    exact (proj1 (eana_index_proper M HM 1 o m E) Ho).
Qed.

Lemma eana_output_step payload codes width bound k rightn rightc n c m d :
  eana_trace M payload codes width bound k rightn rightc ->
  eana_step M n c m d -> eana_output M payload codes width k m d ->
  eana_output M payload codes width k n c.
Proof.
  intros HT HS IH j Hj nn Hnn cc Hcc Hfn Hfc E.
  destruct (eana_step_bits M n c m d HS) as [bit [Hbit Hp]].
  destruct (eana_trace_node M classic HM payload codes width bound k rightn rightc
    j nn cc HT Hj Hfn Hfc) as [[Hon Htc]|(sj & mm & dd & Hsj & Hsjk & Hfmm & Hfdd & HS')].
  - exfalso. apply (eana_step_not_small M classic HM 1 n c m d ltac:(lia)); [|exact HS].
    exact (proj2 (eana_index_proper M HM 1 n nn E) Hon).
  - apply (proj1 (eana_step_proper M classic HM nn cc mm dd n cc mm dd
      (er_eq_sym M A n nn E) (er_eq_refl M A cc) (er_eq_refl M A mm) (er_eq_refl M A dd))) in HS'.
    destruct (eana_step_bits M n cc mm dd HS') as [bit' [Hbit' Hp']].
    destruct (eana_double_bit_input_unique M classic HM bit bit' m mm n Hbit Hbit') as [Ebit Em].
    subst bit'.
    pose proof (IH sj Hsjk mm (ean_field_bound M classic HM payload width sj mm Hfmm)
      dd (ean_field_bound M classic HM codes width sj dd Hfdd) Hfmm Hfdd Em) as Ed.
    apply (eana_prefix_output_unique [true;bit] d c cc Hp).
    exact (proj2 (eana_prefix_proper M classic HM [true;bit] d cc dd cc Ed (er_eq_refl M A cc)) Hp').
Qed.

Theorem eana_positive_output_unique n c m d : er_equality M n m ->
  eana_positive M n c -> eana_positive M m d -> er_equality M c d.
Proof.
  intros E Hleft (k & payload & codes & width & bound & sn & span & cap &
    Hk & HB & Hw & Hsn & Hspan & Hcap & HP & HC & HT).
  pose (parameters := enc_values M [payload;codes;width;k]).
  assert (Houtput : eana_output M payload codes width k n c).
  { apply (proj1 (eana_output_denote M classic HM payload codes width k n c)).
    refine (eana_positive_induction M classic HM eana_output_formula parameters eana_output_delta0 _ _ n c Hleft).
    - intros o two Ho Htwo. apply (proj2 (eana_output_denote M classic HM payload codes width k o two)).
      exact (eana_output_initial payload codes width bound k m d o two HT Ho Htwo).
    - intros nn cc mm dd HS IH. apply (proj2 (eana_output_denote M classic HM payload codes width k nn cc)).
      exact (eana_output_step payload codes width bound k m d nn cc mm dd HT HS
        (proj1 (eana_output_denote M classic HM payload codes width k mm dd) IH)). }
  destruct HT as (z & o & two & Hz & Ho & Htwo & Hm & Hd & Hlast & Hend & Hedges).
  exact (Houtput z (ean_zero_le M classic HM z k Hz)
    m (ean_field_bound M classic HM payload width z m Hm)
    d (ean_field_bound M classic HM codes width z d Hd) Hm Hd E).
Qed.

Theorem eana_atom_output_unique n c d : eana_atom M n c -> eana_atom M n d -> er_equality M c d.
Proof.
  intros [[Hz Hc]|[b [Hbc [Hb Hp]]]] [[Hz' Hd]|[b' [Hbd [Hb' Hp']]]].
  - exact (eana_index_unique M HM 4 c d Hc Hd).
  - exfalso. exact (eana_positive_nonzero M classic HM n b' Hb' Hz).
  - exfalso. exact (eana_positive_nonzero M classic HM n b Hb Hz').
  - apply (eana_prefix_output_unique [false;true] b c d Hp).
    exact (proj2 (eana_prefix_proper M classic HM [false;true] b d b' d
      (eana_positive_output_unique n b n b' (er_eq_refl M A n) Hb Hb') (er_eq_refl M A d)) Hp').
Qed.

End AtomFunctionality.
Print Assumptions eana_positive_output_unique.
Print Assumptions eana_atom_output_unique.
