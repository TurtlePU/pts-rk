(** Finite Extensionality and hierarchy contexts with arbitrary native
    term holes. Fixed variable literals are rebound without decoding holes. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec EARelationalSemantics EARelationalModelLaws
  EANativeFieldSemantics EANativeTowerSemantics EAProofSyntaxPatterns
  EAProofPredicateDirectAxioms EAProofPredicateNumeral EAProofPredicateBinaryHAxioms
  EAProofNativeAtomsValues EAProofNativeAtomsPrefixHelpers EAProofNativeFixedSyntax
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeContextPatterns
  EAProofNativeContextTruth EAProofNativeContextTruthDerived EAProofNativeContextValues
  EAProofNativeDerivedTruth EACodedSatisfactionAccess EACodedSatisfactionTerms
  EACodedSatisfactionTables EACodedSatisfactionTruncationSemantics.
Import ListNotations.
Unset Implicit Arguments.

Definition eac_binary_h_fields {X : Type} (t u tr ur v0 vh1 : X) i :=
  match i with 0 => t | 1 => u | 2 => tr | 3 => ur | 4 => v0 | _ => vh1 end.
Definition eac_binary_h_pieces i := match i with
  | 0 => EAPCode 0 | 1 => EAPCode 1 | 2 => EAPCode 2 | 3 => EAPCode 3
  | 4 => EAPFixed (enc_term (Var 0)) | _ => EAPFixed (enc_term (vh (Var 1))) end.
Definition eac_binary_h_context kind := match kind with
  | EAP_Ext => eap_pat_iff (eap_pat_eq (EAPCode 0) (EAPCode 1))
      (eap_pat_all (eap_pat_iff (eap_pat_mem (EAPCode 4) (EAPCode 2))
        (eap_pat_mem (EAPCode 4) (EAPCode 3))))
  | EAP_Hierarchy => eap_pat_iff (eap_pat_mem (EAPCode 1) (eap_pat_vh (EAPCode 0)))
      (eap_pat_ex (eap_pat_and (eap_pat_mem (EAPCode 4) (EAPCode 2))
        (eap_pat_all (eap_pat_imp (eap_pat_mem (EAPCode 4) (EAPCode 3))
          (eap_pat_mem (EAPCode 4) (EAPCode 5)))))) end.
Definition eac_binary_h_meaning M D stride values c w n B fields kind assignment :=
  let V := fun i a x => ecs_value M values D stride (fields i) a x in
  let R := fun i j => eac_atomic_value M true D (V i) (V j) in
  match kind with
  | EAP_Ext => eac_atomic_value M false D (V 0) (V 1) assignment <->
      eac_quantifier M D stride (fun b => R 4 2 b <-> R 4 3 b) assignment
  | EAP_Hierarchy => eac_atomic_value M true D (V 1) (eac_vh_value M D c w n B (V 0)) assignment <->
      exists x b, ~er_order M D x /\ ecs_truncated_push M assignment D stride x b /\
        R 4 2 b /\ eac_quantifier M D stride (fun a => R 4 3 a -> R 4 5 a) b
  end.

Section Contexts.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eac_binary_h_rebind kind t u tr ur v0 vh1 numbers code :
  eann_fixed_value M (enc_term (Var 0)) v0 -> eann_fixed_value M (enc_term (vh (Var 1))) vh1 ->
  (eas_pattern_values M (eap_binary_h_claim_pattern kind) (eap_four t u tr ur) numbers code <->
   eas_pattern_values M (eac_binary_h_context kind) (eac_binary_h_fields t u tr ur v0 vh1) numbers code).
Proof.
  intros H0 H1.
  assert (E : eann_pattern_bind (eac_binary_h_context kind) eac_binary_h_pieces = eap_binary_h_claim_pattern kind)
    by (destruct kind; reflexivity).
  rewrite <- E. apply eann_pattern_bind_values.
  intros [|[|[|[|[|i]]]]] x; cbn [eac_binary_h_pieces eac_binary_h_fields eas_pattern_values eap_four]; try reflexivity.
  - split.
    + intro Hx. exact (eana_index_unique M HM _ x v0 Hx H0).
    + intro Hx. exact (proj2 (eana_index_proper M HM _ x v0 Hx) H0).
  - split.
    + intro Hx. exact (eana_index_unique M HM _ x vh1 Hx H1).
    + intro Hx. exact (proj2 (eana_index_proper M HM _ x vh1 Hx) H1).
Qed.

Theorem eac_binary_h_context_typed kind : eac_h_pattern (fun _ => true) false (eac_binary_h_context kind).
Proof.
  destruct kind; unfold eac_binary_h_context, eap_pat_iff, eap_pat_and, eap_pat_ex; repeat constructor;
    match goal with |- eac_h_pattern ?sort _ (EAPCode ?i) => exact (EAC_Hole sort i) end.
Qed.

Theorem eac_binary_h_claim_typed kind t u tr ur numbers code :
  eas_h_typed M true t -> eas_h_typed M true u -> eas_h_typed M true tr -> eas_h_typed M true ur ->
  eas_pattern_values M (eap_binary_h_claim_pattern kind) (eap_four t u tr ur) numbers code ->
  eas_h_typed M false code.
Proof.
  intros Ht Hu Htr Hur Hclaim.
  destruct (eann_fixed_total M HM (enc_term (Var 0))) as [v0 H0],
    (eann_fixed_total M HM (enc_term (vh (Var 1)))) as [vh1 H1].
  apply (eac_pattern_typed M classic HM (fun _ => true) false (eac_binary_h_context kind)
    (eac_binary_h_context_typed kind) (eac_binary_h_fields t u tr ur v0 vh1) numbers code).
  - intros [|[|[|[|[|i]]]]]; cbn [eac_binary_h_fields]; try assumption.
    + exact (eann_fixed_term_typed M classic HM (Var 0) v0 eq_refl H0).
    + exact (eann_fixed_term_typed M classic HM (vh (Var 1)) vh1 eq_refl H1).
  - exact (proj1 (eac_binary_h_rebind kind t u tr ur v0 vh1 numbers code H0 H1) Hclaim).
Qed.

Variables cap D slots stride values truths c w n B z vlength tlength k : er_carrier M.
Variables fields numbers : nat -> er_carrier M.
Hypothesis Hz : er_zero M z.
Hypothesis Hhead : ean_field M c w z D.
Hypothesis Htrace : ent_tower_trace M c w n B.
Hypothesis Hvalues : ecs_term_table M cap D slots stride c w n B vlength values.
Hypothesis Htruths : ecs_truth_table M cap D stride values tlength truths.
Hypothesis Hcapacity : ecs_capacity M D k stride.
Hypothesis Hholes : forall i, eas_h_typed M true (fields i).

Theorem eac_binary_h_context_meaning kind :
  eac_truth_meaning M cap stride truths fields numbers (fun _ => true) (eac_binary_h_context kind)
    (eac_binary_h_meaning M D stride values c w n B fields kind).
Proof.
  destruct kind; cbn [eac_binary_h_context eac_binary_h_meaning];
    repeat first [exact classic | exact HM | exact Hvalues | exact Htruths | exact Hcapacity | exact Hholes |
      exact Hz | exact Hhead | exact Htrace |
      match goal with
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_iff _ _) _ => eapply eac_meaning_iff
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_and _ _) _ => eapply eac_meaning_and
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_ex _) _ => eapply eann_meaning_ex
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_all _) _ => eapply eac_meaning_all
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_imp _ _) _ => eapply eac_meaning_imp
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_eq _ _) _ => eapply eac_meaning_atomic with (membership := false)
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_mem _ _) _ => eapply eac_meaning_atomic with (membership := true)
      | |- eac_value_meaning _ _ _ _ _ _ _ (eap_pat_vh _) _ => eapply eac_meaning_vh
      | |- eac_value_meaning _ _ _ _ _ _ _ (EAPCode _) _ => eapply eac_meaning_value_hole
      end].
Qed.

End Contexts.
Print Assumptions eac_binary_h_rebind.
Print Assumptions eac_binary_h_claim_typed.
Print Assumptions eac_binary_h_context_meaning.
