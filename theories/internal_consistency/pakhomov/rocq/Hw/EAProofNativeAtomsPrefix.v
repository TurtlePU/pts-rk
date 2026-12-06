(** Uniform prefix freedom and payload injectivity for the literal Atom
    graph in every original EA model.  The proof compares two supplied
    traces by a displayed bounded parsing invariant. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EANativeFieldSemantics EANativeFields EANativeOrder
  EANativeRelationTrace EAAckermannNumerals EAProofNativeSyntaxValues EAProofNativeSyntaxConcat
  EAProofNativeAtomsValues EAProofNativeAtomsInduction EAProofNativeAtomsBounds
  EAProofNativeAtomsPrefixHelpers EAProofNativeAtomsPrefixSyntax.
Import ListNotations.
Unset Implicit Arguments.

Section AtomPrefix.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eana_prefix_right_bound bits b c : eana_prefix M bits b c -> er_order M b c.
Proof. intros [a [_ H]]. exact (eana_concat_right_bound M classic HM a b c H). Qed.

Lemma eana_parse_initial payload codes width bound k n c cap o two :
  eana_trace M payload codes width bound k n c ->
  eaa_index_value M 1 o -> eaa_index_value M 2 two ->
  eana_parse M payload codes width k cap o two.
Proof.
  intros HT Ho Htwo j Hj m Hm d Hd s Hs t Ht out Hout Hfm Hfd Hleft Hright.
  assert (Hfalse : eana_prefix M [false] s out) by (exists two; auto).
  destruct (eana_trace_node M classic HM payload codes width bound k n c j m d HT Hj Hfm Hfd)
    as [[Hom Htd]|(sj & mm & dd & Hsj & Hsjk & Hfmm & Hfdd & HS)].
  - split; [exact (eana_index_unique M HM 1 o m Ho Hom)|].
    exact (proj2 (eana_prefix_bit_unique M classic HM false false s t out Hfalse
      ltac:(exists d; auto))).
  - destruct (eana_step_bits M m d mm dd HS) as [bit [Hbit Hp]].
    destruct (eana_prefix_append M classic HM [true;bit] dd d t out Hp Hright) as [r [_ Hr]].
    exfalso. exact (eana_prefix_false_true M classic HM bit s r out Hfalse Hr).
Qed.

Lemma eana_parse_step payload codes width bound k rightn rightc cap n c m d :
  eana_trace M payload codes width bound k rightn rightc ->
  eana_step M n c m d -> eana_parse M payload codes width k cap m d ->
  eana_parse M payload codes width k cap n c.
Proof.
  intros HT HS IH j Hj nn Hnn cc Hcc s Hs t Ht out Hout Hfn Hfc Hleft Hright.
  destruct (eana_step_bits M n c m d HS) as [bit [Hbit Hp]].
  destruct (eana_prefix_append M classic HM [true;bit] d c s out Hp Hleft) as [r [Hr Hpr]].
  destruct (eana_trace_node M classic HM payload codes width bound k rightn rightc
    j nn cc HT Hj Hfn Hfc) as [[Hon Htc]|(sj & mm & dd & Hsj & Hsjk & Hfmm & Hfdd & HS')].
  - exfalso. exact (eana_prefix_false_true M classic HM bit t r out ltac:(exists cc; auto) Hpr).
  - destruct (eana_step_bits M nn cc mm dd HS') as [bit' [Hbit' Hp']].
    destruct (eana_prefix_append M classic HM [true;bit'] dd cc t out Hp' Hright) as [r' [Hr' Hpr']].
    destruct (eana_prefix_two_unique M classic HM true bit true bit' r r' out Hpr Hpr') as [_ [Ebit Err']].
    subst bit'.
    assert (Hrr : er_order M r cap) by (exact (ean_order_transitive M classic HM r out cap
      (eana_prefix_right_bound [true;bit] r out Hpr) Hout)).
    assert (Hright' : eas_concat_values M dd t r).
    { apply (proj2 (eas_concat_values_proper M classic HM dd t r dd t r'
        (er_eq_refl M A dd) (er_eq_refl M A t) Err')), Hr'. }
    destruct (IH sj Hsjk mm (ean_field_bound M classic HM payload width sj mm Hfmm)
      dd (ean_field_bound M classic HM codes width sj dd Hfdd)
      s Hs t Ht r Hrr Hfmm Hfdd Hr Hright') as [Emm Est].
    split; [exact (eana_double_bit_unique M HM bit m n mm nn Emm Hbit Hbit')|exact Est].
Qed.

Theorem eana_positive_prefix_unique n c m d s t out :
  eana_positive M n c -> eana_positive M m d ->
  eas_concat_values M c s out -> eas_concat_values M d t out ->
  er_equality M n m /\ er_equality M s t.
Proof.
  intros Hleft (k & payload & codes & width & bound & sn & span & cap & Hk & HB & Hw & Hsn & Hspan & Hcap & HP & HC & HT)
    Hcs Hdt.
  pose (parameters := enc_values M [payload;codes;width;k;out]).
  assert (Hparse : eana_parse M payload codes width k out n c).
  { apply (proj1 (eana_parse_denote M classic HM payload codes width k out n c)).
    refine (eana_positive_induction M classic HM eana_parse_formula parameters eana_parse_delta0 _ _ n c Hleft).
    - intros o two Ho Htwo. apply (proj2 (eana_parse_denote M classic HM payload codes width k out o two)).
      exact (eana_parse_initial payload codes width bound k m d out o two HT Ho Htwo).
    - intros nn cc mm dd HS IH. apply (proj2 (eana_parse_denote M classic HM payload codes width k out nn cc)).
      exact (eana_parse_step payload codes width bound k m d out nn cc mm dd HT HS
        (proj1 (eana_parse_denote M classic HM payload codes width k out mm dd) IH)). }
  destruct HT as (z & o & two & Hz & Ho & Htwo & Hm & Hd & Hlast & Hend & Hedges).
  exact (Hparse z (ean_zero_le M classic HM z k Hz)
    m (ean_field_bound M classic HM payload width z m Hm)
    d (ean_field_bound M classic HM codes width z d Hd)
    s (eana_concat_right_bound M classic HM c s out Hcs)
    t (eana_concat_right_bound M classic HM d t out Hdt)
    out (ean_order_reflexive M classic HM out) Hm Hd Hcs Hdt).
Qed.

Lemma eana_atom_prefix_payload n c m d s t out :
  eana_atom M n c -> eana_atom M m d ->
  eas_concat_values M c s out -> eas_concat_values M d t out ->
  er_equality M n m /\ er_equality M s t.
Proof.
  intros [[Hn Hc]|[b [Hbc [Hnb Hpc]]]] [[Hm Hd]|[b' [Hbd [Hmb' Hpd]]]] Hcs Hdt.
  - assert (Hps : eana_prefix M [false;false] s out) by (exists c; auto).
    assert (Hpt : eana_prefix M [false;false] t out) by (exists d; auto).
    split; [exact (er_zero_unique M A n m Hn Hm)|].
    exact (proj2 (proj2 (eana_prefix_two_unique M classic HM false false false false s t out Hps Hpt))).
  - assert (Hps : eana_prefix M [false;false] s out) by (exists c; auto).
    destruct (eana_prefix_append M classic HM [false;true] b' d t out Hpd Hdt) as [r [_ Hpr]].
    destruct (eana_prefix_two_unique M classic HM false false false true s r out Hps Hpr) as [_ [E _]]. discriminate.
  - assert (Hpt : eana_prefix M [false;false] t out) by (exists d; auto).
    destruct (eana_prefix_append M classic HM [false;true] b c s out Hpc Hcs) as [r [_ Hpr]].
    destruct (eana_prefix_two_unique M classic HM false true false false r t out Hpr Hpt) as [_ [E _]]. discriminate.
  - destruct (eana_prefix_append M classic HM [false;true] b c s out Hpc Hcs) as [r [Hr Hpr]],
      (eana_prefix_append M classic HM [false;true] b' d t out Hpd Hdt) as [r' [Hr' Hpr']].
    destruct (eana_prefix_two_unique M classic HM false true false true r r' out Hpr Hpr') as [_ [_ E]].
    apply (eana_positive_prefix_unique n b m b' s t r Hnb Hmb' Hr).
    exact (proj2 (eas_concat_values_proper M classic HM b' t r b' t r'
      (er_eq_refl M A b') (er_eq_refl M A t) E) Hr').
Qed.

Theorem eana_atom_prefix_unique n c m d s t out :
  eana_atom M n c -> eana_atom M m d ->
  eas_concat_values M c s out -> eas_concat_values M d t out ->
  er_equality M n m /\ er_equality M c d /\ er_equality M s t.
Proof.
  intros Hn Hm Hcs Hdt.
  destruct (eana_atom_prefix_payload n c m d s t out Hn Hm Hcs Hdt) as [En Est].
  split; [exact En|]. split; [|exact Est].
  apply (eas_concat_right_cancel M classic HM c d s out Hcs).
  exact (proj2 (eas_concat_values_proper M classic HM d s out d t out
    (er_eq_refl M A d) Est (er_eq_refl M A out)) Hdt).
Qed.

Theorem eana_atom_nonzero n c : eana_atom M n c -> ~er_zero M c.
Proof.
  intros H Hz. destruct (er_binary_total M A 0 n n) as [nn Hnn].
  exact (eana_atom_twice M classic HM n c nn H Hnn (ean_zero_le M classic HM c nn Hz)).
Qed.

Theorem eana_atom_injective n m c : eana_atom M n c -> eana_atom M m c -> er_equality M n m.
Proof.
  intros Hn Hm. destruct (eas_concat_total M classic HM c c
    (eana_atom_nonzero n c Hn) (eana_atom_nonzero n c Hn)) as [out Hout].
  exact (proj1 (eana_atom_prefix_unique n c m c c c out Hn Hm Hout Hout)).
Qed.

End AtomPrefix.
Print Assumptions eana_positive_prefix_unique.
Print Assumptions eana_atom_prefix_unique.
Print Assumptions eana_atom_injective.
