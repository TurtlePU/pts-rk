(** Semantic core of the exact H separation claim.  The two literal
    renamings are isolated as explicit transport premises for the native
    transform development; subset existence and both quantifiers are proved. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativeFieldSemantics EAAckermannBits EAAckermannNumerals
  EAProofSyntaxPatterns EAProofPredicateDirectAxioms EAProofPredicateNumeral
  EAProofPredicateBinaryHAxioms EAProofPredicateSeparationAxiom EAProofNativePatterns
  EAProofNativeAtomsVariable EAProofNativeFixedSyntax EAProofNativeSyntaxPatterns
  EAProofNativeSyntaxTyping EAProofNativeContextPatterns EAProofNativeContextTruth
  EAProofNativeContextValues EAProofNativeEqualitySoundness
  EACodedSatisfactionAccess EACodedSatisfactionTerms EACodedSatisfactionTables
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation
  EACodedSatisfactionTruncationLaws EACodedSatisfactionMixedContexts
  EACodedSatisfactionSeparation EACodedSatisfactionSeparationContext.
Import ListNotations.
Unset Implicit Arguments.
Open Scope nat_scope.

Section Soundness.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D slots stride values truths c w n B vlength tlength k : er_carrier M.
Hypothesis Hvalues : ecs_term_table M cap D slots stride c w n B vlength values.
Hypothesis Htruths : ecs_truth_table M cap D stride values tlength truths.
Hypothesis Hkslots : er_successor M k slots.
Hypothesis Hcapacity : ecs_capacity M D k stride.
Hypothesis Hslots : ~er_order M slots cap.

Theorem ecs_sep_claim_sound av pv ar pr numbers code assignment a :
  eas_h_typed M true ar -> eas_h_typed M false pr ->
  eas_pattern_values M eap_sep_claim_pattern (eap_four av pv ar pr) numbers code ->
  er_order M code cap -> ~er_order M stride assignment -> ~er_order M D a ->
  (forall subset, ~er_order M D subset -> forall outer,
    ecs_truncated_push M assignment D stride subset outer ->
    forall x, ~er_order M D x -> forall inner,
      ecs_truncated_push M outer D stride x inner ->
      ecs_value M values D stride ar inner a) ->
  (forall subset, ~er_order M D subset -> forall outer,
    ecs_truncated_push M assignment D stride subset outer ->
    forall x, ~er_order M D x -> forall inner direct,
      ecs_truncated_push M outer D stride x inner ->
      ecs_truncated_push M assignment D stride x direct ->
      (ecs_truth M truths stride pr inner <-> ecs_truth M truths stride pv direct)) ->
  ecs_truth M truths stride code assignment.
Proof.
  intros Har Hpr Hpattern Hcode Ha HaD Hterm Hpredicate.
  destruct (eann_fixed_total M HM (enc_term (Var 0))) as [v0 H0],
    (eann_fixed_total M HM (enc_term (Var 1))) as [v1 H1].
  pose (fields := eap_four v0 v1 ar pr).
  pose proof (proj1 (ecs_sep_pattern_rebind M HM av pv ar pr v0 v1 numbers code H0 H1) Hpattern) as Hrebound.
  assert (Hholes : forall i, eas_h_typed M (ecs_sep_sort i) (fields i)).
  { intros [|[|[|i]]]; cbn [fields eap_four ecs_sep_sort]; try assumption.
    - exact (eann_fixed_term_typed M classic HM (Var 0) v0 eq_refl H0).
    - exact (eann_fixed_term_typed M classic HM (Var 1) v1 eq_refl H1). }
  assert (H0cap : er_order M v0 cap).
  { apply (ean_order_transitive M classic HM v0 code cap); [|exact Hcode].
    exact (eac_pattern_hole_bound M classic HM 0 ecs_sep_context_pattern
      ltac:(unfold ecs_sep_context_pattern, eap_pat_ex, eap_pat_iff, eap_pat_and;
        eauto 30 using EAWCodeHere, EAWCodeLeft, EAWCodeRight) fields numbers code Hrebound). }
  assert (H1cap : er_order M v1 cap).
  { apply (ean_order_transitive M classic HM v1 code cap); [|exact Hcode].
    exact (eac_pattern_hole_bound M classic HM 1 ecs_sep_context_pattern
      ltac:(unfold ecs_sep_context_pattern, eap_pat_ex, eap_pat_iff, eap_pat_and;
        eauto 30 using EAWCodeHere, EAWCodeLeft, EAWCodeRight) fields numbers code Hrebound). }
  destruct (er_zero_total M A) as [z Hz], (er_unary_total M A 0 z) as [one Hzone].
  pose proof (eann_fixed_variable M classic HM 0 z v0 Hz H0) as Hv0.
  assert (Hone : eaa_index_value M 1 one) by (exists z; auto).
  pose proof (eann_fixed_variable M classic HM 1 one v1 Hone H1) as Hv1.
  assert (Hzslots : ~er_order M slots z).
  { intro H. apply Hslots. exact (ean_order_transitive M classic HM slots z cap H
      (ean_order_transitive M classic HM z v0 cap (eana_var_payload_bound M classic HM z v0 Hv0) H0cap)). }
  assert (Honeslots : ~er_order M slots one).
  { intro H. apply Hslots. exact (ean_order_transitive M classic HM slots one cap H
      (ean_order_transitive M classic HM one v1 cap (eana_var_payload_bound M classic HM one v1 Hv1) H1cap)). }
  apply (proj2 (proj2 (ecs_sep_context_denote M classic HM cap D slots stride values truths c w n B
    vlength tlength k fields numbers Hvalues Htruths Hcapacity Hholes) code Hcode Hrebound assignment Ha)).
  destruct (ecs_coded_separation M classic HM D k stride truths pv assignment a Hcapacity HaD)
    as [subset [Hsub [Hsubset Hmembers]]].
  destruct (ecs_truncated_push_total M classic HM assignment D stride subset k Hcapacity Hsubset)
    as [outer [Houter Hpush]].
  unfold ecs_sep_context_meaning, ecs_existential, eac_quantifier.
  exists subset. split; [exact Hsubset|]. exists outer. split; [exact Hpush|].
  intros x Hx inner Hinnerpush.
  pose proof (ecs_truncated_push_bound M classic HM outer D stride x inner k Hcapacity Hx Hinnerpush) as Hinner.
  assert (Hread0 : ecs_value M values D stride v0 inner x).
  { apply (ecs_variable_value_from_field M classic HM cap D slots stride values c w n B vlength Hvalues
      v0 inner z x H0cap Hinner Hv0 Hzslots Hx).
    exact (ecs_truncated_push_first M classic HM outer D stride x inner z Hz Hx Hinnerpush). }
  assert (Hread1 : ecs_value M values D stride v1 inner subset).
  { apply (ecs_variable_value_from_field M classic HM cap D slots stride values c w n B vlength Hvalues
      v1 inner one subset H1cap Hinner Hv1 Honeslots Hsubset).
    apply (proj2 (ecs_truncated_push_access M classic HM outer D stride x inner k slots z one subset
      Hkslots Hcapacity Hzone Honeslots Hx Hinnerpush)).
    exact (ecs_truncated_push_first M classic HM assignment D stride subset outer z Hz Hsubset Hpush). }
  pose proof (Hterm subset Hsubset outer Hpush x Hx inner Hinnerpush) as Hread2.
  destruct (ecs_truncated_push_total M classic HM assignment D stride x k Hcapacity Hx) as [direct [Hdirect Hdirectpush]].
  cbn beta. rewrite (eac_known_atomic M classic HM D stride values fields true 0 1 inner x subset Hx Hsubset Hread0 Hread1),
    (eac_known_atomic M classic HM D stride values fields true 0 2 inner x a Hx HaD Hread0 Hread2).
  change (eaa_member M x subset <-> eaa_member M x a /\ ecs_truth M truths stride pr inner).
  rewrite (Hpredicate subset Hsubset outer Hpush x Hx inner direct Hinnerpush Hdirectpush).
  exact (Hmembers x Hx direct Hdirectpush).
Qed.

End Soundness.
Print Assumptions ecs_sep_claim_sound.
