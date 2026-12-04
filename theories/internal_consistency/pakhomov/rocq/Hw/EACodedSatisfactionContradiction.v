(** The literal frozen contradiction is false in the constructed tables.
    Only its fixed finite syntax is reflected; assignment and proof codes
    still range over the arbitrary original EA model. *)
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec ProofCode
  EARelationalSemantics EARelationalModelLaws EANativeFields EANativeFieldSemantics
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofPredicateHilbertSyntax
  EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeFixedSyntax
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms
  EACodedSatisfactionTables EACodedSatisfactionTruthLaws EACodedSatisfactionQuantifierLaws
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncationLaws EACodedSatisfactionValidity.
Unset Implicit Arguments.

Section Contradiction.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_one_child_bound tag child code cap : er_order M code cap ->
  eas_unary_graph M (EAPFork (EAPFixed (Atom tag)) (EAPCode 0)) child code -> er_order M child cap.
Proof.
  intros Hcode Hg. apply (ecs_child_cap M classic HM child code cap); [|exact Hcode].
  exact (eas_unary_child_strict M classic HM (EAPFixed (Atom tag)) (EAPCode 0) child code
    (or_intror (EAWCodeHere 0)) Hg).
Qed.

Theorem ecs_fixed_contradiction_false cap D slots stride values truths c w n B vlength tlength k z code :
  ecs_term_table M cap D slots stride c w n B vlength values ->
  ecs_truth_table M cap D stride values tlength truths -> ecs_capacity M D k stride ->
  er_zero M z -> ~er_order M D z -> eann_fixed_value M (enc_formula contradiction) code ->
  ~ecs_validity M cap D slots stride truths code.
Proof.
  intros HV HT Hcapacity Hz HD Hliteral [Hcode [Htyped Hvalid]].
  destruct (eann_fixed_total M HM (enc_term (Var 0))) as [v Hv],
    (eann_fixed_total M HM (enc_formula (Eq (Var 0) (Var 0)))) as [eqc Heqc],
    (eann_fixed_total M HM (enc_formula (Not (Eq (Var 0) (Var 0))))) as [neg Hneg],
    (eann_fixed_total M HM (enc_formula (Not (Not (Eq (Var 0) (Var 0)))))) as [nn Hnn],
    (eann_fixed_total M HM (enc_formula (All (Not (Not (Eq (Var 0) (Var 0))))))) as [allc Hallc].
  pose proof (eann_fixed_term_typed M classic HM (Var 0) v eq_refl Hv) as Htv.
  pose proof (eann_fixed_binary M classic HM eap_eq_pattern (enc_term (Var 0)) (enc_term (Var 0))
    (enc_formula (Eq (Var 0) (Var 0))) v v eqc eq_refl Hv Hv Heqc) as Geq.
  pose proof (eann_fixed_unary M classic HM eap_not_pattern (enc_formula (Eq (Var 0) (Var 0)))
    (enc_formula (Not (Eq (Var 0) (Var 0)))) eqc neg eq_refl Heqc Hneg) as Gneg.
  pose proof (eann_fixed_unary M classic HM eap_not_pattern (enc_formula (Not (Eq (Var 0) (Var 0))))
    (enc_formula (Not (Not (Eq (Var 0) (Var 0))))) neg nn eq_refl Hneg Hnn) as Gnn.
  pose proof (eann_fixed_unary M classic HM eap_all_pattern (enc_formula (Not (Not (Eq (Var 0) (Var 0)))))
    (enc_formula (All (Not (Not (Eq (Var 0) (Var 0)))))) nn allc eq_refl Hnn Hallc) as Gall.
  pose proof (eann_fixed_unary M classic HM eap_not_pattern (enc_formula (All (Not (Not (Eq (Var 0) (Var 0))))))
    (enc_formula contradiction) allc code eq_refl Hallc Hliteral) as Gouter.
  pose proof (eas_h_eq_typed M classic HM v v eqc Htv Htv Geq) as Hteq.
  pose proof (eas_h_not_typed M classic HM eqc neg Hteq Gneg) as Htneg.
  pose proof (eas_h_not_typed M classic HM neg nn Htneg Gnn) as Htnn.
  pose proof (eas_h_all_typed M classic HM nn allc Htnn Gall) as Htall.
  pose proof (ecs_one_child_bound 5 allc code cap Hcode Gouter) as Hball.
  pose proof (ecs_one_child_bound 6 nn allc cap Hball Gall) as Hbnn.
  pose proof (ecs_one_child_bound 5 neg nn cap Hbnn Gnn) as Hbneg.
  pose proof (ecs_one_child_bound 5 eqc neg cap Hbneg Gneg) as Hbeq.
  pose proof (ecs_child_cap M classic HM v eqc cap (proj1 (ecs_atomic_children M classic HM false v v eqc Geq)) Hbeq) as Hbv.
  assert (Hzstride : ~er_order M stride z).
  { destruct Hcapacity as [s [l [Hs [Hl He]]]]. exact (ean_zero_fits M classic HM z l Hz stride He). }
  pose proof (Hvalid z Hzstride (ecs_zero_assignment M classic HM z D slots Hz HD)) as Hbad.
  apply (proj1 (ecs_truth_table_not M classic HM cap D stride values truths tlength allc code z
    HT Hcode Hzstride Htall Gouter) Hbad).
  apply (proj2 (ecs_truth_table_all M classic HM cap D stride values truths tlength k nn allc z
    HT Hball Hzstride Hcapacity Htnn Gall)). intros x Hx b Hpush.
  pose proof (ecs_truncated_push_bound M classic HM z D stride x b k Hcapacity Hx Hpush) as Hbstride.
  apply (proj2 (ecs_truth_table_not M classic HM cap D stride values truths tlength neg nn b
    HT Hbnn Hbstride Htneg Gnn)). intro Hnot.
  apply (proj1 (ecs_truth_table_not M classic HM cap D stride values truths tlength eqc neg b
    HT Hbneg Hbstride Hteq Gneg) Hnot).
  destruct (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values v b HV Hbv Hbstride)
    as [value [HvalueD [Hvalue Hcompleted]]].
  apply (proj2 (ecs_truth_table_eq M classic HM cap D stride values truths tlength v v eqc b value value
    HT Hbeq Hbstride Htv Htv Geq HvalueD HvalueD Hvalue Hvalue)). apply er_eq_refl, A.
Qed.

Theorem ecs_contradiction_false cap D slots stride values truths c w n B vlength tlength k z rho code :
  ecs_term_table M cap D slots stride c w n B vlength values ->
  ecs_truth_table M cap D stride values tlength truths -> ecs_capacity M D k stride ->
  er_zero M z -> ~er_order M D z ->
  er_term_denote M rho (eap_literal (eph_code (enc_formula contradiction))) code ->
  ~ecs_validity M cap D slots stride truths code.
Proof.
  intros HV HT Hcapacity Hz HD Hcode.
  apply (ecs_fixed_contradiction_false cap D slots stride values truths c w n B vlength tlength k z code
    HV HT Hcapacity Hz HD).
  exact (proj1 (eann_fixed_denote M HM rho (enc_formula contradiction) code) Hcode).
Qed.

End Contradiction.

Print Assumptions ecs_fixed_contradiction_false.
Print Assumptions ecs_contradiction_false.
