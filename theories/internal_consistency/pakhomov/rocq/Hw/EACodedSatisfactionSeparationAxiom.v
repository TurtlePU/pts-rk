(** The literal separation axiom assembled from native witness extraction,
    bounded subset comprehension, and the checked transform interfaces. *)
From Stdlib Require Import Arith.PeanoNat.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeTowerSemantics EAAckermannNumerals
  EAProofSyntaxPatterns EAProofSyntaxTransformTermInstances EAProofPredicateDirectAxioms
  EAProofPredicateNumeral EAProofPredicateBinaryHAxioms EAProofPredicateSeparationAxiom
  EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeContextValues
  EAProofNativeTransformFormulaGraph EAProofNativeTransformPushValues EAProofNativeTransformAssignments
  EAProofNativeRenamingTruth
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms EACodedSatisfactionTables
  EACodedSatisfactionValidity EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation
  EACodedSatisfactionTruncationLaws EACodedSatisfactionSeparationBindings
  EACodedSatisfactionSeparationContext EACodedSatisfactionSeparationSoundness.
Unset Implicit Arguments.
Open Scope nat_scope.

Section SeparationAxiom.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D slots stride values truths c w n B z vlength tlength k : er_carrier M.
Hypothesis Hz : er_zero M z.
Hypothesis Hhead : ean_field M c w z D.
Hypothesis Htrace : ent_tower_trace M c w n B.
Hypothesis Hvalues : ecs_term_table M cap D slots stride c w n B vlength values.
Hypothesis Htruths : ecs_truth_table M cap D stride values tlength truths.
Hypothesis Hslots : ~er_order M slots cap.
Hypothesis Hkslots : er_successor M k slots.
Hypothesis Hcapacity : ecs_capacity M D k stride.

Lemma ecs_sep_pattern_bounds av pv ar pr numbers tag code :
  eas_pattern_values M eap_sep_tag_pattern (eap_four av pv ar pr) numbers tag ->
  eas_pattern_values M eap_sep_claim_pattern (eap_four av pv ar pr) numbers code ->
  er_order M tag cap -> er_order M code cap ->
  er_order M av cap /\ er_order M pv cap /\ er_order M ar cap /\ er_order M pr cap.
Proof.
  intros Htag Hclaim Htc Hcc. repeat split.
  - exact (ean_order_transitive M classic HM av tag cap
      (eac_pattern_hole_bound M classic HM 0 eap_sep_tag_pattern
        ltac:(unfold eap_sep_tag_pattern; eauto 8 using EAWCodeHere, EAWCodeLeft, EAWCodeRight)
        (eap_four av pv ar pr) numbers tag Htag) Htc).
  - exact (ean_order_transitive M classic HM pv tag cap
      (eac_pattern_hole_bound M classic HM 1 eap_sep_tag_pattern
        ltac:(unfold eap_sep_tag_pattern; eauto 8 using EAWCodeHere, EAWCodeLeft, EAWCodeRight)
        (eap_four av pv ar pr) numbers tag Htag) Htc).
  - exact (ean_order_transitive M classic HM ar code cap
      (eac_pattern_hole_bound M classic HM 2 eap_sep_claim_pattern
        ltac:(unfold eap_sep_claim_pattern, eap_pat_ex, eap_pat_iff, eap_pat_and;
          eauto 30 using EAWCodeHere, EAWCodeLeft, EAWCodeRight)
        (eap_four av pv ar pr) numbers code Hclaim) Hcc).
  - exact (ean_order_transitive M classic HM pr code cap
      (eac_pattern_hole_bound M classic HM 3 eap_sep_claim_pattern
        ltac:(unfold eap_sep_claim_pattern, eap_pat_ex, eap_pat_iff, eap_pat_and;
          eauto 30 using EAWCodeHere, EAWCodeLeft, EAWCodeRight)
        (eap_four av pv ar pr) numbers code Hclaim) Hcc).
Qed.

Theorem ecs_sep_axiom_valid_from_rename
    (Hrename : forall depth source target left right,
      eant_formula_transform M eapt_rename_variable z depth source target ->
      er_order M source cap -> er_order M target cap ->
      ecs_assignment M left D slots -> ecs_assignment M right D slots ->
      ~er_order M stride left -> ~er_order M stride right ->
      eant_rename_assignments M cap D depth left right ->
      (ecs_truth M truths stride source left <-> ecs_truth M truths stride target right))
    rho tag claim tagvalue code :
  er_term_denote M rho tag tagvalue -> er_term_denote M rho claim code ->
  er_order M tagvalue cap -> er_order M code cap ->
  er_formula_denote M rho (eap_sep_axiom_formula tag claim) ->
  ecs_validity M cap D slots stride truths code.
Proof.
  intros Htag Hcode Htagcap Hcodecap Hax.
  destruct (er_unary_total M A 0 z) as [unit Hunit], (er_unary_total M A 0 unit) as [two Htwo].
  assert (Hunit_index : eaa_index_value M 1 unit) by (exists z; auto).
  assert (Htwo_index : eaa_index_value M 2 two) by (exists unit; auto).
  destruct (ecs_sep_native M classic HM rho tag claim tagvalue code z unit two Htag Hcode Hz
    Hunit_index Htwo_index Hax) as (av & pv & ar & pr & Hav & Hpv & Har & Hpr & Hlift & Hren & Htaggraph & Hpattern).
  destruct (ecs_sep_pattern_bounds av pv ar pr (fun _ => z) tagvalue code Htaggraph Hpattern Htagcap Hcodecap)
    as [Havcap [Hpvcap [Harcap Hprcap]]].
  split; [exact Hcodecap|]. split.
  - exact (ecs_sep_claim_typed M classic HM av pv ar pr (fun _ => z) code Har Hpr Hpattern).
  - intros assignment Ha HA.
    destruct (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values av assignment
      Hvalues Havcap Ha) as [a [HaD [Hread _]]].
    apply (ecs_sep_claim_sound M classic HM cap D slots stride values truths c w n B vlength tlength k
      Hvalues Htruths Hkslots Hcapacity Hslots av pv ar pr (fun _ => z) code assignment a
      Har Hpr Hpattern Hcodecap Ha HaD).
    + intros subset Hsubset outer Houter x Hx inner Hinner.
      exact (proj1 (eant_lift_two_push M classic HM cap D slots stride values c w n B z vlength k
        Hz Hhead Htrace Hvalues Hslots Hkslots Hcapacity two assignment outer inner subset x av ar
        Htwo_index HA Ha Hsubset Houter Hx Hinner Hav Hlift Havcap Harcap a) Hread).
    + intros subset Hsubset outer Houter x Hx inner direct Hinner Hdirect.
      pose proof (ecs_truncated_push_assignment M classic HM assignment D stride subset outer k slots
        Hkslots Hcapacity HA Hsubset Houter) as HAouter.
      symmetry. apply (Hrename unit pv pr direct inner Hren Hpvcap Hprcap).
      * exact (ecs_truncated_push_assignment M classic HM assignment D stride x direct k slots
          Hkslots Hcapacity HA Hx Hdirect).
      * exact (ecs_truncated_push_assignment M classic HM outer D stride x inner k slots
          Hkslots Hcapacity HAouter Hx Hinner).
      * exact (ecs_truncated_push_bound M classic HM assignment D stride x direct k Hcapacity Hx Hdirect).
      * exact (ecs_truncated_push_bound M classic HM outer D stride x inner k Hcapacity Hx Hinner).
      * exact (eant_rename_assignments_one M classic HM cap D slots stride k Hslots Hkslots Hcapacity
          z unit assignment outer direct inner subset x Hz Hunit Hsubset Hx Houter Hdirect Hinner).
Qed.

Theorem ecs_sep_axiom_valid rho tag claim tagvalue code :
  er_term_denote M rho tag tagvalue -> er_term_denote M rho claim code ->
  er_order M tagvalue cap -> er_order M code cap ->
  er_formula_denote M rho (eap_sep_axiom_formula tag claim) ->
  ecs_validity M cap D slots stride truths code.
Proof.
  exact (ecs_sep_axiom_valid_from_rename
    (eant_rename_truth_at M classic HM cap D slots stride values truths c w n B z vlength tlength k
      Hz Hhead Htrace Hvalues Htruths Hslots Hkslots Hcapacity z)
    rho tag claim tagvalue code).
Qed.

End SeparationAxiom.
Print Assumptions ecs_sep_pattern_bounds.
Print Assumptions ecs_sep_axiom_valid_from_rename.
Print Assumptions ecs_sep_axiom_valid.
