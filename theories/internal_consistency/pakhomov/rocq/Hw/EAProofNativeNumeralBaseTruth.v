(** Exact empty-set and set-successor truth in the same bounded H carrier
    used for the numeral ordinal witness. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec EARelationalSemantics EARelationalModelLaws
  EANativeFieldSemantics EANativeFields EANativeRecoding EANativeTowerSemantics
  EAAckermannBits EAAckermannNumerals EAAckermannModelCarrier EAAckermannNumeralsModel
  EAProofNativeAtomsValues EAProofNativeFixedSyntax EAProofNativeFixedTruth EAProofNativeFixedQuantifiers
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms EACodedSatisfactionTables
  EACodedSatisfactionTruncationSemantics.
Unset Implicit Arguments.

Section NumeralBaseTruth.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Context (cap D slots stride values truths length tower width height B : er_carrier M)
  (z : eah_carrier M D).
Context (Hz : er_zero M (eah_value M D z)) (Hhead : ean_field M tower width (eah_value M D z) D)
  (Htower : ent_tower_trace M tower width height B)
  (Hvalues : ecs_term_table M cap D slots stride tower width height B length values)
  (Htruths : ecs_truth_table M cap D stride values length truths)
  (Hslots : ~er_order M slots cap)
  (k : er_carrier M) (Hkslots : er_successor M k slots) (Hcapacity : ecs_capacity M D k stride).
Let N := eah_structure M tower width height B D z.
Let AN := eah_tower_algebra M classic HM tower width height B D z Hz Hhead Htower.

Theorem eann_empty_table_denote code assignment (a : eah_carrier M D) :
  eann_fixed_value M (enc_formula (empty (Var 0))) code -> er_order M code cap ->
  ecs_assignment M assignment D slots -> ~er_order M stride assignment ->
  ean_field M assignment D (eah_value M D z) (eah_value M D a) ->
  (ecs_truth M truths stride code assignment <-> eaa_numeral M 0 (eah_value M D a)).
Proof.
  intros Hcode Hcap HA Ha Hfirst. pose (rho := fun _ : nat => a).
  change (ecs_truth M truths stride code assignment <-> eaa_numeral M 0 (eah_value M D (rho 0))).
  rewrite <- (eaan_empty_denote M classic HM tower width height B D z AN rho).
  apply (eann_fixed_all_qf_truth M classic HM cap D slots stride values truths length tower width height B z
    Hz Hhead Htower Hvalues Htruths Hslots k Hkslots Hcapacity
    (Not (mem (Var 0) (Var 1))) (EANN_QNot _ (EANN_QMem 0 1)) code assignment rho Hcode Hcap HA Ha).
  intros [|i] Hi ni Hni.
  - exact (enc_field_index M classic HM assignment D (eah_value M D z) ni (eah_value M D a)
      (er_zero_unique M A (eah_value M D z) ni Hz Hni) Hfirst).
  - cbn [occurs occurs_term mem] in Hi. discriminate.
Qed.

Theorem eann_empty_table_true code assignment a :
  eann_fixed_value M (enc_formula (empty (Var 0))) code -> er_order M code cap ->
  ecs_assignment M assignment D slots -> ~er_order M stride assignment ->
  ~er_order M D a -> er_zero M a -> ean_field M assignment D (eah_value M D z) a ->
  ecs_truth M truths stride code assignment.
Proof.
  intros Hcode Hcap HA Ha HaD Hzero Hfirst.
  apply (proj2 (eann_empty_table_denote code assignment (exist _ a HaD) Hcode Hcap HA Ha Hfirst)).
  intros i Hi. exact (eaa_member_zero M classic HM i a Hzero Hi).
Qed.

Theorem eann_successor_table_denote code assignment (a b : eah_carrier M D) one :
  eann_fixed_value M (enc_formula (successor (Var 0) (Var 1))) code -> er_order M code cap ->
  ecs_assignment M assignment D slots -> ~er_order M stride assignment ->
  eaa_index_value M 1 one ->
  ean_field M assignment D (eah_value M D z) (eah_value M D a) ->
  ean_field M assignment D one (eah_value M D b) ->
  (ecs_truth M truths stride code assignment <-> eaa_set_successor M (eah_value M D a) (eah_value M D b)).
Proof.
  intros Hcode Hcap HA Ha Hone Hfirst Hsecond.
  pose (rho := er_extend N a (fun _ => b)).
  change (ecs_truth M truths stride code assignment <->
    eaa_set_successor M (eah_value M D (rho 0)) (eah_value M D (rho 1))).
  rewrite <- (eaan_successor_denote M classic HM tower width height B D z AN rho).
  assert (HQ : eann_qf
    (Iff (mem (Var 0) (Var 2)) (Or (Eq (Var 0) (Var 1)) (mem (Var 0) (Var 1))))).
  { unfold Iff, And, Or. repeat constructor. }
  apply (eann_fixed_all_qf_truth M classic HM cap D slots stride values truths length tower width height B z
    Hz Hhead Htower Hvalues Htruths Hslots k Hkslots Hcapacity _ HQ code assignment rho Hcode Hcap HA Ha).
  intros [|[|i]] Hi ni Hni.
  - exact (enc_field_index M classic HM assignment D (eah_value M D z) ni (eah_value M D a)
      (er_zero_unique M A (eah_value M D z) ni Hz Hni) Hfirst).
  - exact (enc_field_index M classic HM assignment D one ni (eah_value M D b)
      (eana_index_unique M HM 1 one ni Hone Hni) Hsecond).
  - cbn [occurs occurs_term mem Iff And Or] in Hi. discriminate.
Qed.

End NumeralBaseTruth.
Print Assumptions eann_empty_table_denote.
Print Assumptions eann_empty_table_true.
Print Assumptions eann_successor_table_denote.
