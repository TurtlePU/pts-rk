(** Native MP and Gen preserve the actual bounded-definable claim predicate.
    Axiom preservation is retained as the precise remaining family premise. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeInduction EAProofSyntaxHConstructors EAProofNativeSyntaxPatterns
  EAProofNativeSyntaxTyping EAProofNativeSyntaxViews EAProofNativeSyntaxTags
  EAProofNativeSyntaxDeterminacy EAProofNativeContextPatterns
  EAProofPredicateHilbertSyntax EAProofPredicateHilbertArraySyntax
  EAProofNativeHilbertRules EAProofNativeHilbertArrays
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionConstructorValues
  EACodedSatisfactionTruthLaws EACodedSatisfactionQuantifierLaws EACodedSatisfactionTables
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionValidity.
Unset Implicit Arguments.

Section Rules.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).

Theorem ecs_typed_imp_target a b c : eas_h_typed M false a -> eas_h_typed M false c ->
  eas_binary_graph M eap_imp_pattern a b c -> eas_h_typed M false b.
Proof.
  intros Ha Hc Hg. destruct (eas_h_formula_view M classic HM c Hc) as [H|[H|[H|[H|H]]]].
  - destruct H as (x & y & Hx & Hy & Htx & Hty & Hxy). exfalso.
    pose proof (ecs_formula_kind_unique M classic HM EAS_Imp EAS_Eq a b x y c Hg Hxy) as E. discriminate E.
  - destruct H as (x & y & Hx & Hy & Htx & Hty & Hxy). exfalso.
    pose proof (ecs_formula_kind_unique M classic HM EAS_Imp EAS_Mem a b x y c Hg Hxy) as E. discriminate E.
  - destruct H as (x & y & Hx & Hy & Htx & Hty & Hxy).
    destruct (eas_h_imp_injective_values M classic HM a b x y c Ha Htx Hg Hxy) as [Ea Eb].
    exact (proj2 (eas_h_typed_proper M HM false b y Eb) Hty).
  - destruct H as (x & Hx & Htx & Hxc). exfalso.
    pose proof (ecs_formula_kind_unique M classic HM EAS_Imp EAS_Not a b x x c Hg Hxc) as E. discriminate E.
  - destruct H as (x & Hx & Htx & Hxc). exfalso.
    pose proof (ecs_formula_kind_unique M classic HM EAS_Imp EAS_All a b x x c Hg Hxc) as E. discriminate E.
Qed.

Theorem ecs_validity_mp cap D slots stride values truths length a b c :
  ecs_truth_table M cap D stride values length truths -> er_order M b cap ->
  eas_binary_graph M eap_imp_pattern a b c ->
  ecs_validity M cap D slots stride truths c -> ecs_validity M cap D slots stride truths a ->
  ecs_validity M cap D slots stride truths b.
Proof.
  intros Htable Hb Hg [Hc [HtypedC HC]] [Ha [HtypedA HA]].
  pose proof (ecs_typed_imp_target a b c HtypedA HtypedC Hg) as HtypedB.
  split; [exact Hb|]. split; [exact HtypedB|]. intros assignment Hass Hvalid.
  apply (proj1 (ecs_truth_table_imp M classic HM cap D stride values truths length a b c assignment
    Htable Hc Hass HtypedA HtypedB Hg) (HC assignment Hass Hvalid)), (HA assignment Hass Hvalid).
Qed.

Theorem ecs_validity_gen cap D slots stride values truths length k a c :
  ecs_truth_table M cap D stride values length truths -> er_successor M k slots -> ecs_capacity M D k stride ->
  er_order M c cap -> eas_unary_graph M eap_all_pattern a c ->
  ecs_validity M cap D slots stride truths a -> ecs_validity M cap D slots stride truths c.
Proof.
  intros Htable Hslots Hcapacity Hc Hg [Ha [Htyped HA]]. split; [exact Hc|]. split.
  - exact (eas_h_all_typed M classic HM a c Htyped Hg).
  - intros assignment Hass Hvalid.
    exact (ecs_truth_table_generalize M classic HM cap D stride values truths length k slots a c assignment
      Htable Hc Hass Hslots Hcapacity Hvalid Htyped Hg HA).
Qed.

Theorem ecs_validity_rule_laws cap D slots stride values truths length k ax :
  ecs_truth_table M cap D stride values length truths -> er_successor M k slots -> ecs_capacity M D k stride ->
  (forall rho ta tc a c, er_term_denote M rho ta a -> er_term_denote M rho tc c ->
    er_order M a cap -> er_order M c cap -> er_formula_denote M rho (ax ta tc) ->
    ecs_validity M cap D slots stride truths c) ->
  ehn_rule_laws M cap (ecs_validity M cap D slots stride truths) ax.
Proof.
  intros Htable Hslots Hcapacity Haxiom. constructor; [exact Haxiom| |].
  - intros rho ta tb tc a b c Ha Hb Hc Hacap Hbcap Hccap Hgraph HC HA.
    apply (ecs_validity_mp cap D slots stride values truths length a b c Htable Hbcap); [|exact HC|exact HA].
    exact (proj1 (eas_binary_graph_denote M classic HM rho eap_imp_pattern ta tb tc a b c Ha Hb Hc) Hgraph).
  - intros rho ta tc a c Ha Hc Hacap Hccap Hgraph HA.
    apply (ecs_validity_gen cap D slots stride values truths length k a c Htable Hslots Hcapacity Hccap); [|exact HA].
    exact (proj1 (eas_unary_graph_denote M classic HM rho eap_all_pattern ta tc a c Ha Hc) Hgraph).
Qed.

Theorem ecs_native_proof_validity cap D slots stride values truths length k ax rho tcap troot tc c :
  ecs_truth_table M cap D stride values length truths -> er_successor M k slots -> ecs_capacity M D k stride ->
  (forall tau ta tb a b, er_term_denote M tau ta a -> er_term_denote M tau tb b ->
    er_order M a cap -> er_order M b cap -> er_formula_denote M tau (ax ta tb) ->
    ecs_validity M cap D slots stride truths b) ->
  er_term_denote M rho tcap cap -> er_term_denote M rho tc c ->
  er_formula_denote M rho (eph_proof_formula ax tcap troot tc) -> ecs_validity M cap D slots stride truths c.
Proof.
  intros Htable Hslots Hcapacity Haxiom Hcap Hc Hproof.
  exact (ehn_proof_sound M classic HM cap (ecs_validity M cap D slots stride truths) ax
    (ecs_validity_bounded_definable M classic HM cap D slots stride truths)
    (ecs_validity_rule_laws cap D slots stride values truths length k ax Htable Hslots Hcapacity Haxiom)
    rho tcap troot tc c Hcap Hc Hproof).
Qed.

End Rules.

Print Assumptions ecs_typed_imp_target.
Print Assumptions ecs_validity_mp.
Print Assumptions ecs_validity_gen.
Print Assumptions ecs_validity_rule_laws.
Print Assumptions ecs_native_proof_validity.
