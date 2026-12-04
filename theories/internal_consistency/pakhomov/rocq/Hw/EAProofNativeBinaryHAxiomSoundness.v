(** Validity of the exact Extensionality and hierarchy axiom graphs.
    Every shift is discharged by native truncated-assignment transport. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeFieldSemantics EANativeTowerSemantics
  EAAckermannNumerals EAAckermannVBarExistence EAProofSyntaxPatterns
  EAProofPredicateBinaryHAxioms EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeContextValues EAProofNativeFixedSyntax EAProofNativeBinaryHAxiomBindings
  EAProofNativeBinaryHContexts EAProofNativeBinaryHSoundness EAProofNativeTransformPushValues
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms EACodedSatisfactionTables
  EACodedSatisfactionValidity EACodedSatisfactionTruncationSemantics.
Unset Implicit Arguments.

Lemma eac_binary_h_context_occurs kind i : (i < 5)%nat -> eaw_code_occurs i (eac_binary_h_context kind).
Proof.
  destruct kind; intros Hi; destruct i as [|[|[|[|[|i]]]]]; try lia;
    unfold eac_binary_h_context; eauto 40 using EAWCodeHere, EAWCodeLeft, EAWCodeRight.
Qed.

Section Soundness.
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

Theorem eac_binary_h_axiom_valid rho kind tag claim code :
  er_term_denote M rho claim code -> er_order M code cap ->
  er_formula_denote M rho (eap_binary_h_axiom_formula kind tag claim) ->
  ecs_validity M cap D slots stride truths code.
Proof.
  intros Hcode Hcodecap Hax.
  destruct (er_term_total M A rho tag) as [tagvalue Htag],
    (er_term_total M A rho one) as [unit Hunit],
    (er_term_total M A rho (eap_binary_h_amount kind)) as [amount Hamount].
  destruct (eac_binary_h_native M classic HM rho kind tag claim tagvalue code z unit amount
    Htag Hcode Hz Hunit Hamount Hax) as (t & u & tr & ur & Ht & Hu & Htr & Hur & Hlift & Hlift' & Htaggraph & Hpattern).
  split; [exact Hcodecap|]. split.
  - exact (eac_binary_h_claim_typed M classic HM kind t u tr ur (fun _ => z) code Ht Hu Htr Hur Hpattern).
  - intros assignment Ha HA.
    destruct (eann_fixed_total M HM (enc_term (Var 0))) as [v0 H0],
      (eann_fixed_total M HM (enc_term (vh (Var 1)))) as [vh1 H1].
    pose (fields := eac_binary_h_fields t u tr ur v0 vh1).
    pose proof (proj1 (eac_binary_h_rebind M HM kind t u tr ur v0 vh1 (fun _ => z) code H0 H1) Hpattern) as Hrebound.
    fold fields in Hrebound.
    assert (Hholes : forall i, eas_h_typed M true (fields i)).
    { intros [|[|[|[|[|i]]]]]; cbn [fields eac_binary_h_fields]; try assumption.
      - exact (eann_fixed_term_typed M classic HM (Var 0) v0 eq_refl H0).
      - exact (eann_fixed_term_typed M classic HM (vh (Var 1)) vh1 eq_refl H1). }
    assert (Hbounds : forall i, (i < 5)%nat -> er_order M (fields i) cap).
    { intros i Hi. exact (ean_order_transitive M classic HM (fields i) code cap
        (eac_pattern_hole_bound M classic HM i (eac_binary_h_context kind)
          (eac_binary_h_context_occurs kind i Hi) fields (fun _ => z) code Hrebound) Hcodecap). }
    destruct (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values t assignment
      Hvalues (Hbounds 0 ltac:(lia)) Ha) as [a [HaD [HreadA _]]],
      (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values u assignment
      Hvalues (Hbounds 1 ltac:(lia)) Ha) as [b [HbD [HreadB _]]].
    apply (proj2 (proj2 (eac_binary_h_context_meaning M classic HM cap D slots stride values truths c w n B z
      vlength tlength k fields (fun _ => z) Hz Hhead Htrace Hvalues Htruths Hcapacity Hholes kind)
      code Hcodecap Hrebound assignment Ha)).
    assert (Hunit_index : eaa_index_value M 1 unit) by exact Hunit.
    assert (Hleft : forall x, ~er_order M D x -> forall outer, ecs_truncated_push M assignment D stride x outer ->
      ecs_value M values D stride (fields 2) outer a).
    { intros x Hx outer Hpush. exact (proj1 (eant_lift_one_push M classic HM cap D slots stride values c w n B z
        vlength k Hz Hhead Htrace Hvalues Hslots Hkslots Hcapacity unit assignment outer x t tr
        Hunit_index HA Ha Hx Hpush Ht Hlift (Hbounds 0 ltac:(lia)) (Hbounds 2 ltac:(lia)) a) HreadA). }
    destruct kind.
    + apply (eac_extensionality_meaning M classic HM cap D slots stride values c w n B z vlength k
        Hz Hvalues Hslots Hcapacity fields assignment a b H0 (Hbounds 4 ltac:(lia)) HaD HbD HreadA HreadB Hleft).
      intros x Hx outer Hpush.
      assert (Hamount_index : eaa_index_value M 1 amount) by exact Hamount.
      exact (proj1 (eant_lift_one_push M classic HM cap D slots stride values c w n B z vlength k
        Hz Hhead Htrace Hvalues Hslots Hkslots Hcapacity amount assignment outer x u ur
        Hamount_index HA Ha Hx Hpush Hu Hlift' (Hbounds 1 ltac:(lia)) (Hbounds 3 ltac:(lia)) b) HreadB).
    + assert (Hvh1cap : er_order M (fields 5) cap).
      { exact (ean_order_transitive M classic HM (fields 5) code cap
          (eac_pattern_hole_bound M classic HM 5 (eac_binary_h_context EAP_Hierarchy)
            ltac:(unfold eac_binary_h_context; eauto 40 using EAWCodeHere, EAWCodeLeft, EAWCodeRight)
            fields (fun _ => z) code Hrebound) Hcodecap). }
      destruct (eav_graph_total M classic HM c w n B z D a Hz Hhead Htrace HaD) as [v [Hv Hgraph]].
      apply (eac_hierarchy_meaning M classic HM cap D slots stride values c w n B z vlength k
        Hz Hhead Htrace Hvalues Hslots Hkslots Hcapacity fields assignment a b v H0 (Hbounds 4 ltac:(lia))
        H1 Hvh1cap HaD HbD Hv HreadA HreadB Hgraph Hleft).
      intros x Hx outer Houter y Hy inner Hinner.
      assert (Hamount_index : eaa_index_value M 2 amount) by exact Hamount.
      exact (proj1 (eant_lift_two_push M classic HM cap D slots stride values c w n B z vlength k
        Hz Hhead Htrace Hvalues Hslots Hkslots Hcapacity amount assignment outer inner x y u ur
        Hamount_index HA Ha Hx Houter Hy Hinner Hu Hlift' (Hbounds 1 ltac:(lia)) (Hbounds 3 ltac:(lia)) b) HreadB).
Qed.

End Soundness.
Print Assumptions eac_binary_h_axiom_valid.
