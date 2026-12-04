(** Bounded subset comprehension, by original EA bounded induction.
    The offset allows the induction to recurse on the high bits while
    retaining the exact original predicate and its arbitrary parameters. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeInduction EANativeModelLaws EANativeOrder EANativePredecessor
  EANativeCodingSyntax EANativeFieldSemantics EANativeFields
  EAAckermannBits EAAckermannComprehensionSyntax
  EAAckermannComprehensionAlgebra EAAckermannComprehensionSemantics.
Unset Implicit Arguments.

Section Comprehension.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let B := ean_model_base_laws M classic HM.

Lemma eaa_filter_low p rho c d k z o u r i :
  eaa_one M o -> er_equality M i z -> ean_field M c o z u -> ean_field M d o z r ->
  (er_equality M r o <-> er_equality M u o /\ eaa_predicate_at M p rho k z) ->
  (eaa_member M i d <-> eaa_member M i c /\ eaa_predicate_at M p rho k i).
Proof.
  intros Ho Ei Hu Hr E.
  rewrite (eaa_member_proper M classic HM i z d d Ei (er_eq_refl M A d)),
    (eaa_member_proper M classic HM i z c c Ei (er_eq_refl M A c)),
    (eaa_predicate_at_proper M HM p rho k k i z (er_eq_refl M A k) Ei).
  rewrite (eaa_member_of_field M classic HM d o z r Ho Hr),
    (eaa_member_of_field M classic HM c o z u Ho Hu). exact E.
Qed.

Theorem eaa_filter_stage_exists p rho C n : delta0b TEA p = true ->
  eaa_filter_stage M p rho C n.
Proof.
  intro Hp. apply (ean_definable_induction M classic HM (eaa_filter_stage M p rho C)).
  - exists (eaa_comprehension_predicate p), (er_extend M C rho). split.
    + exact (eaa_comprehension_predicate_delta0 p Hp).
    + apply eaa_comprehension_predicate_denote; assumption.
  - intros z Hz k c Hk Hc Hsum.
    destruct (eaa_one_total M HM) as [o Ho].
    destruct (ean_field_total M classic HM c o z) as [u [Huc Hu]].
    destruct (eaa_choose_digit M classic HM u o (eaa_predicate_at M p rho k z) Ho
      (ean_field_fits M HM c o z u Hu)) as [r [Hru [Hfit E]]].
    exists r. split; [exact (ean_order_transitive M classic HM r u c Hru Huc)|].
    intros i Hi. apply (eaa_filter_low p rho c r k z o u r i Ho
      (proj1 (erb_order_zero M B i z Hz) Hi) Hu
      (ean_field_small M classic HM r o z Hz Hfit) E).
  - intros n' sn Hsn IH k c Hk Hc Hsum.
    destruct (eaa_one_total M HM) as [o Ho], (er_zero_total M A) as [z Hz],
      (er_unary_total M A 0 k) as [sk Hsk].
    pose proof (eaa_sum_le_shift M classic HM k sk n' sn C Hsk Hsn Hsum) as Hsum'.
    destruct (ean_shift_total M classic HM c o) as [q [Hqc Hq]].
    destruct (IH sk q (eaa_sum_le_left M classic HM sk n' C Hsum')
      (ean_order_transitive M classic HM q c C Hqc Hc) Hsum') as [d [Hd Hdpre]].
    destruct (ean_field_total M classic HM c o z) as [u [_ Hu]].
    destruct (eaa_choose_digit M classic HM u o (eaa_predicate_at M p rho k z) Ho
      (ean_field_fits M HM c o z u Hu)) as [r [Hru [Hfit E]]].
    destruct (ean_prepend_total M HM d o r) as [e He].
    exists e. split.
    + exact (eaa_prepend_order M classic HM d q o r u e c Hd Hru He
        (ean_field_decomposition M classic HM c o q z u Hz Hq Hu)).
    + intros i Hi. destruct (ean_predecessor_cases M classic HM i) as [Hiz|[j [_ Hji]]].
      * exact (eaa_filter_low p rho c e k z o u r i Ho
          (er_zero_unique M A i z Hiz Hz) Hu
          (ean_prepend_first M classic HM d o r e z Hz Hfit He) E).
      * rewrite <- (eaa_member_shift M classic HM e d o j i Ho Hji
          (proj1 (ean_prepend_split M classic HM d o r e Hfit He))),
          <- (eaa_member_shift M classic HM c q o j i Ho Hji Hq),
          <- (eaa_predicate_at_shift M classic HM p rho k sk j i Hsk Hji).
        apply Hdpre. exact (proj2 (ean_successor_order M classic HM j n' i sn Hji Hsn) Hi).
Qed.

Theorem eaa_subset_comprehension p rho a : delta0b TEA p = true ->
  exists b, er_order M b a /\ forall i,
    (eaa_member M i b <->
      eaa_member M i a /\ er_formula_denote M (er_extend M i rho) p).
Proof.
  intro Hp. destruct (er_zero_total M A) as [z Hz].
  assert (Hsum : eaa_sum_le M z a a).
  { exists a. split.
    - exact (proj2 (eaa_add_zero_left M classic HM z a a Hz) (er_eq_refl M A a)).
    - apply ean_order_reflexive; assumption. }
  destruct (eaa_filter_stage_exists p rho a a Hp z a
    (ean_zero_le M classic HM z a Hz) (ean_order_reflexive M classic HM a) Hsum)
    as [b [Hb Hpre]]. exists b. split; [exact Hb|]. intro i.
  destruct (eaa_classical_cases classic (er_order M i a)) as [Hi|Hi].
  - rewrite <- (eaa_predicate_at_zero M classic HM p rho z i Hz). exact (Hpre i Hi).
  - split.
    + intro Hib. exfalso. apply Hi. exact (ean_order_transitive M classic HM i b a
        (eaa_member_index_bound M classic HM i b Hib) Hb).
    + intros [Hia _]. exfalso. exact (Hi (eaa_member_index_bound M classic HM i a Hia)).
Qed.

End Comprehension.

Print Assumptions eaa_filter_stage_exists.
Print Assumptions eaa_subset_comprehension.
