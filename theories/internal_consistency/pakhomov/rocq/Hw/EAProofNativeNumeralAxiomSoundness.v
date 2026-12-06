(** Uniform native soundness of the literal HNumeral branch.  Its schema
    index is a model value extracted from the actual axiom graph, and one
    half-height tower and one pair of satisfaction tables serve every use. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EAInterpretation EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeDivision EANativeCodingSyntax EANativeEvalTactics EANativeFieldSemantics
  EANativeTowerSemantics EASumSemantics EAAckermannModelCarrier HRelationalSemantics
  EAAckermannOrdinalTrace EAProofPredicateNumeralAxiom EAProofNativeSyntaxPatterns
  EAProofNativeSyntaxTyping EAProofNativeNumeralWitnesses EAProofNativeNumeralResources
  EAProofNativeNumeralTyping EAProofNativeNumeralTruthSyntax EAProofNativeNumeralTruth
  EAProofNativeDerivedTruth EACodedSatisfactionAssignments EACodedSatisfactionAccess
  EACodedSatisfactionTerms EACodedSatisfactionTables EACodedSatisfactionValidity
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation HConsistencyPredicate.
Import ListNotations.
Unset Implicit Arguments.

Definition eann_hnum_validity M cap D slots stride truths := forall rho ta tc tag claim,
  er_term_denote M rho ta tag -> er_term_denote M rho tc claim ->
  er_order M tag cap -> er_order M claim cap ->
  er_formula_denote M rho (eap_hnum_axiom_formula ta tc) -> ecs_validity M cap D slots stride truths claim.

Section NumeralAxioms.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eann_hnum_axiom_valid cap D slots stride values truths length tower width height B (z : eah_carrier M D) k :
  ean_half_relation M cap height -> er_zero M (eah_value M D z) ->
  ean_field M tower width (eah_value M D z) D -> ent_tower_trace M tower width height B ->
  ecs_term_table M cap D slots stride tower width height B length values ->
  ecs_truth_table M cap D stride values length truths -> ~er_order M slots cap ->
  er_successor M k slots -> ecs_capacity M D k stride ->
  eann_hnum_validity M cap D slots stride truths.
Proof.
  intros Hhalf Hz Hhead Htower Hvalues Htruths Hslots Hkslots Hcapacity
    rho ta tc tag claim Htag Hclaim Htagcap Hclaimcap Haxiom.
  destruct (eann_hnum_axiom_below_half M classic HM rho ta tc tag claim cap height
    Htag Hclaim Htagcap Hhalf Haxiom) as (index & code & Hindex & Hcodeclaim & Hnum & Hex).
  pose proof (ean_order_transitive M classic HM code claim cap Hcodeclaim Hclaimcap) as Hcodecap.
  destruct (eao_ordinal_below_tower M classic HM tower width height B (eah_value M D z) D index
    Hz Hhead Htower Hindex) as [ordinal [HordinalD Hordinal]].
  pose proof (eann_numeral_ordinal_truth M classic HM cap D slots stride values truths length tower width height B z
    Hz Hhead Htower Hvalues Htruths Hslots k Hkslots Hcapacity
    (enc_values M [code;index]) (Var 1) (Var 0) index code ordinal
    ltac:(enc_eval A) ltac:(enc_eval A) Hnum Hordinal) as [Htyped Htruth].
  split; [exact Hclaimcap|]. split.
  - apply (eann_formula_pattern_typed M classic HM eap_hnum_ex_pattern
      ltac:(repeat constructor) (fun _ => code) (fun _ => eah_value M D z) claim
      ltac:(intro; exact Htyped)).
    exact (eann_unary_values M classic HM eap_hnum_ex_pattern code claim (eah_value M D z) Hz Hex).
  - intros assignment Hassignment HA.
    apply (proj2 (eann_ex_table_truth M classic HM cap D stride values truths length Htruths
      k code claim assignment Hcapacity Hclaimcap Hassignment Htyped Hex)).
    destruct (ecs_quantifier_assignment_total M classic HM assignment D stride ordinal k slots
      Hkslots Hcapacity HA HordinalD) as [updated [Hupdated [HU Hpush]]].
    exists ordinal,updated. split; [exact HordinalD|]. split; [exact Hpush|].
    apply (Htruth Hcodecap HordinalD updated Hupdated HU).
    exact (ecs_truncated_push_first M classic HM assignment D stride ordinal updated (eah_value M D z)
      Hz HordinalD Hpush).
Qed.

(** The tables in the soundness theorem are constructively supplied by the
    already proved original-EA bounded recursions. *)
Theorem eann_model_numeral_truth_tables cap D tower width height B (z : eah_carrier M D) :
  ean_half_relation M cap height -> er_zero M (eah_value M D z) ->
  ean_field M tower width (eah_value M D z) D -> ent_tower_trace M tower width height B ->
  exists slots stride length values truths,
    er_successor M cap slots /\ ecs_capacity M D cap stride /\ er_multiplication M slots stride length /\
    ecs_term_table M cap D slots stride tower width height B length values /\
    ecs_truth_table M cap D stride values length truths /\ eann_hnum_validity M cap D slots stride truths.
Proof.
  intros Hhalf Hz Hhead Htower.
  destruct (er_unary_total M A 0 cap) as [slots Hslots],
    (er_binary_total M A 1 D slots) as [span Hspan],
    (er_unary_total M A 1 span) as [stride Hstride],
    (er_binary_total M A 1 slots stride) as [length Hlength].
  assert (Hcapacity : ecs_capacity M D cap stride) by (exists slots,span; auto).
  destruct (ecs_term_table_exists M classic HM cap D slots stride tower width height B
    (eah_value M D z) slots length Hz (eah_value_bound M D z) Hslots Hlength) as [values Hvalues].
  destruct (ecs_truth_table_exists M classic HM cap D stride values slots length Hslots Hlength) as [truths Htruths].
  exists slots,stride,length,values,truths. split; [exact Hslots|]. split; [exact Hcapacity|].
  split; [exact Hlength|]. split; [exact Hvalues|]. split; [exact Htruths|].
  exact (eann_hnum_axiom_valid cap D slots stride values truths length tower width height B z cap
    Hhalf Hz Hhead Htower Hvalues Htruths (ean_successor_strict M classic HM cap slots Hslots) Hslots Hcapacity).
Qed.

(** The actual packet supplies positivity of the half-height.  No decoded
    standard proof, chosen schema bound, or assumed numeral truth is used. *)
Theorem eann_counterproof_numeral_truth_tables cap rho :
  eas_domain M double_superexp_cut_template cap -> er_formula_denote M (er_extend M cap rho) PrfCntH ->
  exists height D tower (z : eah_carrier M D) slots stride length values truths,
    ean_half_relation M cap height /\ ~er_zero M height /\
    er_zero M (eah_value M D z) /\ ean_field M tower D (eah_value M D z) D /\
    ent_tower_trace M tower D height D /\ hr_model (eah_structure M tower D height D D z) /\
    er_successor M cap slots /\ ecs_capacity M D cap stride /\ er_multiplication M slots stride length /\
    ecs_term_table M cap D slots stride tower D height D length values /\
    ecs_truth_table M cap D stride values length truths /\ eann_hnum_validity M cap D slots stride truths.
Proof.
  intros Hcut Hproof.
  destruct (eann_counterproof_model_resources M classic HM cap rho Hcut Hproof)
    as (height & D & tower & z & Hhalf & Hheight & Hz & Hhead & Htower & Hmodel & Hfit).
  destruct (eann_model_numeral_truth_tables cap D tower D height D z Hhalf Hz Hhead Htower)
    as (slots & stride & length & values & truths & Hslots & Hcapacity & Hlength & Hvalues & Htruths & Hnum).
  exists height,D,tower,z,slots,stride,length,values,truths.
  repeat first [assumption|split].
Qed.

End NumeralAxioms.
Print Assumptions eann_hnum_axiom_valid.
Print Assumptions eann_model_numeral_truth_tables.
Print Assumptions eann_counterproof_numeral_truth_tables.
