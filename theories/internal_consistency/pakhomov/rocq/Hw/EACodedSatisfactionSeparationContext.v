(** Exact finite separation claim context over arbitrary native holes.
    Fixed variable literals are rebound to checked native code values. *)
From Stdlib Require Import NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec BitAccess
  EARelationalSemantics EARelationalModelLaws EAAckermannNumerals
  EAProofSyntaxPatterns EAProofPredicateDirectAxioms EAProofPredicateNumeral
  EAProofPredicateBinaryHAxioms EAProofPredicateSeparationAxiom
  EAProofNativeAtomsValues EAProofNativeAtomsPrefixHelpers EAProofNativeFixedSyntax
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeContextPatterns
  EAProofNativeContextTruth EAProofNativeContextTruthDerived EAProofNativeContextValues
  EACodedSatisfactionAccess EACodedSatisfactionTerms EACodedSatisfactionTables
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionMixedContexts.
Unset Implicit Arguments.
Open Scope nat_scope.

Definition ecs_sep_sort (i : nat) := match i with 0 | 1 | 2 => true | _ => false end.
Fixpoint ecs_pattern_codes (pieces : nat -> eap_pattern) p := match p with
  | EAPCode i => pieces i | EAPNatural i => EAPNatural i | EAPFixed t => EAPFixed t
  | EAPFork p q => EAPFork (ecs_pattern_codes pieces p) (ecs_pattern_codes pieces q) end.
Definition ecs_sep_pieces (i : nat) := match i with
  | 0 => EAPFixed (enc_term (Var 0)) | 1 => EAPFixed (enc_term (Var 1))
  | 2 => EAPCode 2 | _ => EAPCode 3 end.
Definition ecs_sep_context_pattern := eap_pat_ex (eap_pat_all
  (eap_pat_iff (eap_pat_mem (EAPCode 0) (EAPCode 1))
    (eap_pat_and (eap_pat_mem (EAPCode 0) (EAPCode 2)) (EAPCode 3)))).
Definition ecs_sep_context_meaning M D stride values truths fields :=
  let V := fun i a x => ecs_value M values D stride (fields i) a x in
  ecs_existential M D stride (eac_quantifier M D stride (fun assignment =>
    eac_atomic_value M true D (V 0) (V 1) assignment <->
    eac_atomic_value M true D (V 0) (V 2) assignment /\
      ecs_truth M truths stride (fields 3) assignment)).

Section Context.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ecs_pattern_codes_denote pieces fields values numbers p :
  (forall i x, eas_pattern_values M (pieces i) fields numbers x <-> er_equality M x (values i)) ->
  forall code, eas_pattern_values M (ecs_pattern_codes pieces p) fields numbers code <->
    eas_pattern_values M p values numbers code.
Proof.
  intro H. induction p as [i|i|t|p IH q IQ]; intro code;
    cbn [ecs_pattern_codes eas_pattern_values]; try reflexivity; [apply H|].
  setoid_rewrite IH. setoid_rewrite IQ. reflexivity.
Qed.

Theorem ecs_sep_pattern_rebind av pv ar pr v0 v1 numbers code :
  eann_fixed_value M (enc_term (Var 0)) v0 -> eann_fixed_value M (enc_term (Var 1)) v1 ->
  (eas_pattern_values M eap_sep_claim_pattern (eap_four av pv ar pr) numbers code <->
   eas_pattern_values M ecs_sep_context_pattern (eap_four v0 v1 ar pr) numbers code).
Proof.
  intros H0 H1.
  change (eas_pattern_values M (ecs_pattern_codes ecs_sep_pieces ecs_sep_context_pattern)
    (eap_four av pv ar pr) numbers code <->
    eas_pattern_values M ecs_sep_context_pattern (eap_four v0 v1 ar pr) numbers code).
  apply ecs_pattern_codes_denote. intros [|[|[|i]]] x;
    cbn [ecs_sep_pieces eas_pattern_values eap_four]; try reflexivity.
  - split.
    + intro Hx. exact (eana_index_unique M HM _ x v0 Hx H0).
    + intro E. exact (proj2 (eana_index_proper M HM _ x v0 E) H0).
  - split.
    + intro Hx. exact (eana_index_unique M HM _ x v1 Hx H1).
    + intro E. exact (proj2 (eana_index_proper M HM _ x v1 E) H1).
Qed.

Theorem ecs_sep_context_typed : eac_h_pattern ecs_sep_sort false ecs_sep_context_pattern.
Proof.
  unfold ecs_sep_context_pattern, eap_pat_ex, eap_pat_iff, eap_pat_and.
  repeat first [apply EAC_Not | apply EAC_All | apply EAC_Imp | apply EAC_Mem |
    match goal with |- eac_h_pattern _ _ (EAPCode ?i) => exact (EAC_Hole ecs_sep_sort i) end].
Qed.

Theorem ecs_sep_context_denote cap D slots stride values truths c w n B vlength tlength k fields numbers :
  ecs_term_table M cap D slots stride c w n B vlength values ->
  ecs_truth_table M cap D stride values tlength truths -> ecs_capacity M D k stride ->
  (forall i, eas_h_typed M (ecs_sep_sort i) (fields i)) ->
  eac_truth_meaning M cap stride truths fields numbers ecs_sep_sort ecs_sep_context_pattern
    (ecs_sep_context_meaning M D stride values truths fields).
Proof.
  intros Hvalues Htruths Hcapacity Hholes. unfold ecs_sep_context_pattern, ecs_sep_context_meaning.
  apply (ecs_meaning_ex M classic HM cap D stride values truths tlength k fields numbers ecs_sep_sort
    Htruths Hcapacity Hholes).
  apply (eac_meaning_all M classic HM cap D stride values truths tlength k fields numbers ecs_sep_sort
    Htruths Hcapacity Hholes).
  apply (eac_meaning_iff M classic HM cap D stride values truths tlength fields numbers ecs_sep_sort Htruths Hholes).
  - exact (ecs_meaning_atomic_holes M classic HM cap D slots stride values truths c w n B vlength tlength
      fields numbers ecs_sep_sort Hvalues Htruths Hholes true 0 1 eq_refl eq_refl).
  - apply (eac_meaning_and M classic HM cap D stride values truths tlength fields numbers ecs_sep_sort Htruths Hholes).
    + exact (ecs_meaning_atomic_holes M classic HM cap D slots stride values truths c w n B vlength tlength
        fields numbers ecs_sep_sort Hvalues Htruths Hholes true 0 2 eq_refl eq_refl).
    + exact (eac_meaning_hole M classic HM cap stride truths fields numbers ecs_sep_sort 3 eq_refl).
Qed.

Theorem ecs_sep_claim_typed av pv ar pr numbers code :
  eas_h_typed M true ar -> eas_h_typed M false pr ->
  eas_pattern_values M eap_sep_claim_pattern (eap_four av pv ar pr) numbers code ->
  eas_h_typed M false code.
Proof.
  intros Har Hpr Hclaim. destruct (eann_fixed_total M HM (enc_term (Var 0))) as [v0 H0],
    (eann_fixed_total M HM (enc_term (Var 1))) as [v1 H1].
  apply (eac_pattern_typed M classic HM ecs_sep_sort false ecs_sep_context_pattern
    ecs_sep_context_typed (eap_four v0 v1 ar pr) numbers code).
  - intros [|[|[|i]]]; cbn [ecs_sep_sort eap_four]; try assumption.
    + exact (eann_fixed_term_typed M classic HM (Var 0) v0 eq_refl H0).
    + exact (eann_fixed_term_typed M classic HM (Var 1) v1 eq_refl H1).
  - exact (proj1 (ecs_sep_pattern_rebind av pv ar pr v0 v1 numbers code H0 H1) Hclaim).
Qed.

End Context.
Print Assumptions ecs_sep_pattern_rebind.
Print Assumptions ecs_sep_context_denote.
Print Assumptions ecs_sep_claim_typed.
