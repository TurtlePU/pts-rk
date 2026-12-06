(** A fixed finite universal context over the actual truncated assignments.
    The literal syntax code bounds every live variable index, so preserving
    its fields requires no closure assumption on the model carrier. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec BitAccess
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeFields EANativeFieldSemantics
  EANativeTowerSemantics EANativeFiniteSemantics EAAckermannNumerals EAAckermannModelCarrier
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofNativePatterns EAProofNativeFixedSyntax
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeFixedTruth
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionTerms
  EACodedSatisfactionTables EACodedSatisfactionTruthLaws EACodedSatisfactionQuantifierLaws
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation EACodedSatisfactionTruncationLaws.
Unset Implicit Arguments.

Lemma eann_qf_occurs_bound p : eann_qf p -> forall i, occurs i p = true ->
  (i <= tree_max_atom (enc_formula p))%nat.
Proof.
  intro Hp. induction Hp as [j k|j k|p q Hp IH Hq IQ|p Hp IH]; intros i Hi.
  - cbn [occurs occurs_term] in Hi. apply orb_true_iff in Hi as [Hi|Hi];
      apply Nat.eqb_eq in Hi; subst; cbn [enc_formula enc_term tree_max_atom]; lia.
  - cbn [occurs occurs_term mem] in Hi. apply orb_true_iff in Hi as [Hi|Hi];
      apply Nat.eqb_eq in Hi; subst; cbn [enc_formula enc_term tree_max_atom mem]; lia.
  - cbn [occurs] in Hi. apply orb_true_iff in Hi as [Hi|Hi];
      [pose proof (IH i Hi)|pose proof (IQ i Hi)]; cbn [enc_formula tree_max_atom]; lia.
  - pose proof (IH i Hi). cbn [enc_formula tree_max_atom]; lia.
Qed.

Section FixedQuantifiers.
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

Lemma eann_fixed_live_below_slots p : eann_qf p -> forall i code ni,
  occurs i p = true -> eann_fixed_value M (enc_formula (All p)) code ->
  er_order M code cap -> eaa_index_value M i ni -> ~er_order M slots ni.
Proof.
  intros Hp i code ni Hi Hcode Hcap Hni.
  assert (Hic : er_order M ni code).
  { apply (proj2 (enfs_index_order M classic HM i
      (N.to_nat (word_code (tree_bits (enc_formula (All p))))) ni code Hni Hcode)).
    pose proof (eann_qf_occurs_bound p Hp i Hi) as Hatom.
    assert (Hatom' : (i <= tree_max_atom (enc_formula (All p)))%nat).
    { change (i <= Nat.max 6 (tree_max_atom (enc_formula p)))%nat. lia. }
    pose proof (tree_code_atom_bound (enc_formula (All p))) as Hbound.
    change (i <= Pos.to_nat (tree_code (enc_formula (All p)) ))%nat. lia. }
  intro H. apply Hslots. exact (ean_order_transitive M classic HM slots ni cap H
    (ean_order_transitive M classic HM ni code cap Hic Hcap)).
Qed.

Lemma eann_push_fields p : eann_qf p -> forall code assignment (rho : er_valuation N) x
    (Hx : ~er_order M D x) pushed,
  eann_fixed_value M (enc_formula (All p)) code -> er_order M code cap ->
  eann_fields_agree M D tower width height B z assignment rho (All p) ->
  ecs_truncated_push M assignment D stride x pushed ->
  eann_fields_agree M D tower width height B z pushed (er_extend N (exist _ x Hx) rho) p.
Proof.
  intros Hp code assignment rho x Hx pushed Hcode Hcap Hfields Hpush [|i] Hi ni Hni.
  - exact (ecs_truncated_push_first M classic HM assignment D stride x pushed ni Hni Hx Hpush).
  - destruct Hni as [pre [Hpre Hsi]].
    change (ean_field M pushed D ni (eah_value M D (rho i))).
    apply (proj2 (ecs_truncated_push_access M classic HM assignment D stride x pushed k slots pre ni
      (eah_value M D (rho i)) Hkslots Hcapacity Hsi
      (eann_fixed_live_below_slots p Hp (S i) code ni Hi Hcode Hcap ltac:(now exists pre)) Hx Hpush)).
    exact (Hfields i Hi pre Hpre).
Qed.

Theorem eann_fixed_all_qf_truth p : eann_qf p -> forall code assignment (rho : er_valuation N),
  eann_fixed_value M (enc_formula (All p)) code -> er_order M code cap ->
  ecs_assignment M assignment D slots -> ~er_order M stride assignment ->
  eann_fields_agree M D tower width height B z assignment rho (All p) ->
  (ecs_truth M truths stride code assignment <-> er_formula_denote N rho (All p)).
Proof.
  intros Hp code assignment rho Hcode Hcap HA Ha Hfields.
  destruct (eann_fixed_total M HM (enc_formula p)) as [child Hchild].
  pose proof (eann_fixed_unary M classic HM eap_all_pattern (enc_formula p) (enc_formula (All p))
    child code eq_refl Hchild Hcode) as Hg.
  assert (Hcc : ~er_order M code child).
  { apply (eas_unary_child_strict M classic HM (EAPFixed (Atom 6)) (EAPCode 0) child code);
      [right; apply EAWCodeHere|exact Hg]. }
  pose proof (ecs_child_cap M classic HM child code cap Hcc Hcap) as Hchildcap.
  rewrite (ecs_truth_table_all M classic HM cap D stride values truths length k child code assignment
    Htruths Hcap Ha Hcapacity (eann_fixed_formula_typed M classic HM p child (eann_qf_language p Hp) Hchild) Hg).
  assert (E : forall x (Hx : ~er_order M D x) pushed,
      ecs_truncated_push M assignment D stride x pushed ->
      (ecs_truth M truths stride child pushed <->
       er_formula_denote N (er_extend N (exist _ x Hx) rho) p)).
  { intros x Hx pushed Hpush.
    apply (eann_fixed_qf_truth M classic HM cap D slots stride values truths length tower width height B z
      Hz Hhead Htower Hvalues Htruths Hslots p Hp child pushed (er_extend N (exist _ x Hx) rho)
      Hchild Hchildcap
      (ecs_truncated_push_assignment M classic HM assignment D stride x pushed k slots Hkslots Hcapacity HA Hx Hpush)
      (ecs_truncated_push_bound M classic HM assignment D stride x pushed k Hcapacity Hx Hpush)).
    exact (eann_push_fields p Hp code assignment rho x Hx pushed Hcode Hcap Hfields Hpush). }
  split.
  - intros H x. destruct x as [x Hx].
    destruct (ecs_truncated_push_total M classic HM assignment D stride x k Hcapacity Hx) as [pushed [Hb Hpush]].
    exact (proj1 (E x Hx pushed Hpush) (H x Hx pushed Hpush)).
  - intros H x Hx pushed Hpush. exact (proj2 (E x Hx pushed Hpush) (H (exist _ x Hx))).
Qed.

End FixedQuantifiers.
Print Assumptions eann_fixed_live_below_slots.
Print Assumptions eann_push_fields.
Print Assumptions eann_fixed_all_qf_truth.
