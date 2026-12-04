(** Actual native numeral truth.  Empty and successor truth are proved from
    the packed constructor tables, then synchronized with the ordinal trace
    by the displayed Delta0 transfer formula. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EANativeOrder EANativeFieldSemantics EANativeFields EANativeRelationTrace EANativeTowerSemantics
  EAAckermannNumerals EAAckermannOrdinalSemantics EAAckermannOrdinalTrace EAAckermannVBarLaw EAAckermannModelCarrier
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofPredicateDirectAxioms EAProofPredicateNumeral
  EAProofNativeAtomsValues EAProofNativeAtomsPrefixHelpers EAProofNativePatterns
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeContextTruth
  EAProofNativeFixedSyntax EAProofNativeFixedTruth EAProofNativeFixedQuantifiers
  EAProofNativeNumerals EAProofNativeNumeralTyping EAProofNativeNumeralBaseTruth
  EAProofNativeNumeralTruthSyntax EAProofNativeDerivedTruth
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms EACodedSatisfactionTables
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation.
Import ListNotations.
Unset Implicit Arguments.

Definition eann_step_context := eap_pat_ex (eap_pat_and (EAPCode 0) (EAPCode 1)).
Lemma eann_step_occurs_left : eaw_code_occurs 0 eann_step_context.
Proof. do 5 apply EAWCodeRight. apply EAWCodeLeft, EAWCodeHere. Qed.
Lemma eann_step_occurs_right : eaw_code_occurs 1 eann_step_context.
Proof. do 7 apply EAWCodeRight. apply EAWCodeHere. Qed.

Section Context.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).

Theorem eann_numeral_step_context rho x y z : er_zero M z ->
  enrt_relation M rho eap_numeral_step_formula x y -> exists s,
    eann_fixed_value M (enc_formula (successor (Var 0) (Var 1))) s /\
    eas_pattern_values M eann_step_context (fun i => match i with O => x | _ => s end) (fun _ => z) y.
Proof.
  intros Hz HS. destruct (eann_fixed_total M HM (enc_formula (successor (Var 0) (Var 1)))) as [s Hs].
  exists s. split; [exact Hs|].
  pose proof (eann_unary_values M classic HM eap_numeral_step_pattern x y z Hz
    (proj1 (eann_numeral_step_graph M classic HM rho x y) HS)) as H.
  pose (fill := fun i => match i with O => EAPCode 0 | _ => EAPFixed (enc_formula (successor (Var 0) (Var 1))) end).
  assert (E : forall i c, eas_pattern_values M (fill i) (fun _ => x) (fun _ => z) c <->
      er_equality M c (match i with O => x | _ => s end)).
  { intros [|i] c; [reflexivity|]. split.
    - intro Hc. exact (eana_index_unique M HM _ c s Hc Hs).
    - intro E. exact (proj2 (eana_index_proper M HM _ c s E) Hs). }
  exact (proj1 (eann_pattern_bind_values M eann_step_context fill (fun _ => x)
    (fun i => match i with O => x | _ => s end) (fun _ => z) E y) H).
Qed.

End Context.

Section NumeralTruth.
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

Theorem eann_numeral_initial_truth rho initial a :
  er_term_denote M rho eap_numeral_initial initial -> er_zero M a ->
  eann_numeral_truth M cap D slots stride truths (eah_value M D z) initial a.
Proof.
  intros Hi Ha. split; [exact (eann_numeral_initial_typed M classic HM rho initial Hi)|].
  intros Hcap HaD assignment Hassignment HA Hfirst.
  exact (eann_empty_table_true M classic HM cap D slots stride values truths length tower width height B z
    Hz Hhead Htower Hvalues Htruths Hslots k Hkslots Hcapacity initial assignment a
    (proj1 (eann_fixed_denote M HM rho _ initial) Hi) Hcap HA Hassignment HaD Ha Hfirst).
Qed.

Theorem eann_numeral_step_truth rho x y a b :
  enrt_relation M rho eap_numeral_step_formula x y -> eaa_set_successor M a b ->
  eann_numeral_truth M cap D slots stride truths (eah_value M D z) x a ->
  eann_numeral_truth M cap D slots stride truths (eah_value M D z) y b.
Proof.
  intros HS Hsucc [Htyped IH]. split; [exact (eann_numeral_step_typed M classic HM rho x y HS Htyped)|].
  intros Hy HbD assignment Hassignment HA Hfirst.
  destruct (eann_numeral_step_context M classic HM rho x y (eah_value M D z) Hz HS) as [s [Hs Hpattern]].
  pose (fields := fun i => match i with O => x | _ => s end).
  assert (Hx : er_order M x cap).
  { exact (ean_order_transitive M classic HM x y cap
      (eann_native_code_bound M classic HM 0 eann_step_context eann_step_occurs_left
        fields (fun _ => eah_value M D z) y Hpattern) Hy). }
  assert (Hscap : er_order M s cap).
  { exact (ean_order_transitive M classic HM s y cap
      (eann_native_code_bound M classic HM 1 eann_step_context eann_step_occurs_right
        fields (fun _ => eah_value M D z) y Hpattern) Hy). }
  assert (Hholes : forall i, eas_h_typed M false (fields i)).
  { intros [|i]; [exact Htyped|exact (eann_fixed_formula_typed M classic HM
      (successor (Var 0) (Var 1)) s eq_refl Hs)]. }
  pose proof (eann_meaning_and M classic HM cap D stride values truths length fields (fun _ => eah_value M D z)
    (fun _ => false) Htruths Hholes (EAPCode 0) (EAPCode 1) _ _
    (eac_meaning_hole M classic HM cap stride truths fields (fun _ => eah_value M D z) (fun _ => false) 0 eq_refl)
    (eac_meaning_hole M classic HM cap stride truths fields (fun _ => eah_value M D z) (fun _ => false) 1 eq_refl)) as Hand.
  pose proof (eann_meaning_ex M classic HM cap D stride values truths length fields (fun _ => eah_value M D z)
    (fun _ => false) Htruths Hholes k _ _ Hcapacity Hand) as [_ Hex].
  apply (proj2 (Hex y Hy Hpattern assignment Hassignment)).
  assert (HaD : ~er_order M D a).
  { exact (eav_member_domain M classic HM D b a HbD (eaa_set_successor_member M HM a b Hsucc)). }
  destruct (ecs_quantifier_assignment_total M classic HM assignment D stride a k slots Hkslots Hcapacity HA HaD)
    as [updated [Hupdated [HU Hpush]]].
  assert (Hnewfirst : ean_field M updated D (eah_value M D z) a).
  { exact (ecs_truncated_push_first M classic HM assignment D stride a updated (eah_value M D z) Hz HaD Hpush). }
  exists a,updated. split; [exact HaD|]. split; [exact Hpush|]. split.
  - exact (IH Hx HaD updated Hupdated HU Hnewfirst).
  - destruct (er_unary_total M A 0 (eah_value M D z)) as [one Hone].
    assert (Honevalue : eaa_index_value M 1 one) by (exists (eah_value M D z); auto).
    assert (HQ : eann_qf
      (Iff (mem (Var 0) (Var 2)) (Or (Eq (Var 0) (Var 1)) (mem (Var 0) (Var 1))))).
    { unfold Iff, And, Or. repeat constructor. }
    assert (Honebelow : ~er_order M slots one).
    { exact (eann_fixed_live_below_slots M classic HM cap slots Hslots _ HQ 1 s one eq_refl Hs Hscap Honevalue). }
    assert (Hsecond : ean_field M updated D one b).
    { exact (proj2 (ecs_truncated_push_access M classic HM assignment D stride a updated k slots
        (eah_value M D z) one b Hkslots Hcapacity Hone Honebelow HaD Hpush) Hfirst). }
    exact (proj2 (eann_successor_table_denote M classic HM cap D slots stride values truths length tower width height B z
      Hz Hhead Htower Hvalues Htruths Hslots k Hkslots Hcapacity s updated
      (exist _ a HaD) (exist _ b HbD) one Hs Hscap HU Hupdated Honevalue Hnewfirst Hsecond) Hsucc).
Qed.

Theorem eann_numeral_ordinal_truth rho tn tc n code ordinal :
  er_term_denote M rho tn n -> er_term_denote M rho tc code ->
  er_formula_denote M rho (eap_numeral_formula tn tc) -> eao_ordinal M n ordinal ->
  eann_numeral_truth M cap D slots stride truths (eah_value M D z) code ordinal.
Proof.
  intros Hn Hcode Hnum Hordinal.
  apply (proj1 (eann_numeral_truth_denote M classic HM cap D slots stride truths
    (eah_value M D z) code ordinal Hz)).
  refine (eapn_numeral_ordinal_synchronize M classic HM eann_numeral_truth_template
    (enc_values M [cap;D;slots;stride;truths]) eann_numeral_truth_delta0 _ _
    rho tn tc n code ordinal Hn Hcode Hnum Hordinal).
  - intros tau initial a Hi Ha.
    exact (proj2 (eann_numeral_truth_denote M classic HM cap D slots stride truths (eah_value M D z) initial a Hz)
      (eann_numeral_initial_truth tau initial a Hi Ha)).
  - intros tau x y a b HS Hsucc IH.
    exact (proj2 (eann_numeral_truth_denote M classic HM cap D slots stride truths (eah_value M D z) y b Hz)
      (eann_numeral_step_truth tau x y a b HS Hsucc
        (proj1 (eann_numeral_truth_denote M classic HM cap D slots stride truths (eah_value M D z) x a Hz) IH))).
Qed.

End NumeralTruth.
Print Assumptions eann_numeral_initial_truth.
Print Assumptions eann_numeral_step_truth.
Print Assumptions eann_numeral_ordinal_truth.
