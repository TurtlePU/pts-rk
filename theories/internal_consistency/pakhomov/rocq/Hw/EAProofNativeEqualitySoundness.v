(** Equality, V-bar congruence and membership congruence of the literal
    direct axiom families in the actual bounded value/truth tables. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeTowerSemantics EAAckermannBits
  EAAckermannVBarSemantics EAAckermannVBarExistence EAProofSyntaxPatterns
  EAProofPredicateDirectAxioms EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeContextPatterns EAProofNativeContextTruth EAProofNativeContextTruthDerived EAProofNativeContextValues
  EAProofNativeDirectAxiomTyping EACodedSatisfactionAccess EACodedSatisfactionConstructorValues
  EACodedSatisfactionTerms EACodedSatisfactionTables EACodedSatisfactionTruthLaws.
Import ListNotations.
Unset Implicit Arguments.

Definition eac_term_meaning M D stride values fields c w n B kind assignment :=
  let V := fun i a x => ecs_value M values D stride (fields i) a x in
  let E := fun P Q => eac_atomic_value M false D P Q assignment in
  let R := fun P Q => eac_atomic_value M true D P Q assignment in
  match kind with
  | EAP_EqRefl => E (V 0%nat) (V 0%nat)
  | EAP_EqEuclid => E (V 0%nat) (V 1%nat) -> E (V 0%nat) (V 2%nat) -> E (V 1%nat) (V 2%nat)
  | EAP_Fn1 => E (V 0%nat) (V 1%nat) ->
      E (eac_vh_value M D c w n B (V 0%nat)) (eac_vh_value M D c w n B (V 1%nat))
  | EAP_Rel2 => E (V 0%nat) (V 1%nat) -> E (V 2%nat) (V 3%nat) ->
      (R (V 0%nat) (V 2%nat) <-> R (V 1%nat) (V 3%nat))
  end.

Section Equality.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D slots stride values truths c w n B z vlength tlength : er_carrier M.
Variables fields numbers : nat -> er_carrier M.
Hypothesis Hz : er_zero M z.
Hypothesis Hhead : ean_field M c w z D.
Hypothesis Htrace : ent_tower_trace M c w n B.
Hypothesis Hvalues : ecs_term_table M cap D slots stride c w n B vlength values.
Hypothesis Htruths : ecs_truth_table M cap D stride values tlength truths.
Hypothesis Hholes : forall i, eas_h_typed M true (fields i).

Theorem eac_term_pattern_meaning kind :
  eac_truth_meaning M cap stride truths fields numbers (fun _ => true) (eap_term_claim_pattern kind)
    (eac_term_meaning M D stride values fields c w n B kind).
Proof.
  destruct kind; cbn [eap_term_claim_pattern eac_term_meaning];
    repeat first [exact classic | exact HM | exact Hvalues | exact Htruths | exact Hholes |
      exact Hz | exact Hhead | exact Htrace |
      match goal with
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_imp _ _) _ => eapply eac_meaning_imp
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_iff _ _) _ => eapply eac_meaning_iff
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_eq _ _) _ => eapply eac_meaning_atomic with (membership := false)
      | |- eac_truth_meaning _ _ _ _ _ _ _ (eap_pat_mem _ _) _ => eapply eac_meaning_atomic with (membership := true)
      | |- eac_value_meaning _ _ _ _ _ _ _ (eap_pat_vh _) _ => eapply eac_meaning_vh
      | |- eac_value_meaning _ _ _ _ _ _ _ (EAPCode _) _ => eapply eac_meaning_value_hole
      end].
Qed.

Lemma eac_known_atomic (membership : bool) i j assignment x y :
  ~er_order M D x -> ~er_order M D y ->
  ecs_value M values D stride (fields i) assignment x -> ecs_value M values D stride (fields j) assignment y ->
  (eac_atomic_value M membership D (fun a u => ecs_value M values D stride (fields i) a u)
     (fun a u => ecs_value M values D stride (fields j) a u) assignment <->
    (if membership then eaa_member M x y else er_equality M x y)).
Proof.
  intros Hx Hy Hix Hjy. split.
  - intros [u [v [Hu [Hv [Hiu [Hjv Htest]]]]]].
    exact (proj1 (ecs_atomic_value_proper M classic HM membership u x v y
      (ecs_value_unique M classic HM values D stride (fields i) assignment u x Hiu Hix)
      (ecs_value_unique M classic HM values D stride (fields j) assignment v y Hjv Hjy)) Htest).
  - intro Htest. exists x,y. auto.
Qed.

Lemma eac_term_meaning_valid kind code assignment : er_order M code cap -> ~er_order M stride assignment ->
  eas_pattern_values M (eap_term_claim_pattern kind) fields numbers code ->
  eac_term_meaning M D stride values fields c w n B kind assignment.
Proof.
  intros Hcode Ha Hpattern. destruct kind; cbn [eac_term_meaning].
  - assert (Hfieldcap : er_order M (fields 0%nat) cap).
    { apply (ean_order_transitive M classic HM (fields 0%nat) code cap); [|exact Hcode].
      eapply (eac_pattern_hole_bound M classic HM 0 (eap_term_claim_pattern EAP_EqRefl)); [|exact Hpattern].
      apply EAWCodeRight, EAWCodeLeft, EAWCodeHere. }
    destruct (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values (fields 0%nat)
      assignment Hvalues Hfieldcap Ha) as [x [Hx [Hvalue _]]].
    exists x,x. repeat split; assumption || apply er_eq_refl, A.
  - intros [x [y [Hx [Hy [H0x [H1y Exy]]]]]] [u [v [Hu [Hv [H0u [H2v Euv]]]]]].
    exists y,v. split; [exact Hy|]. split; [exact Hv|]. split; [exact H1y|]. split; [exact H2v|].
    exact (er_eq_trans M A y x v (er_eq_sym M A x y Exy)
      (er_eq_trans M A x u v (ecs_value_unique M classic HM values D stride (fields 0%nat) assignment x u H0x H0u) Euv)).
  - intros [x [y [Hx [Hy [H0x [H1y Exy]]]]]].
    destruct (eav_graph_total M classic HM c w n B z D x Hz Hhead Htrace Hx) as [u [Hu Hxu]].
    exists u,u. split; [exact Hu|]. split; [exact Hu|]. split.
    + exists x. auto.
    + split; [|apply er_eq_refl, A]. exists y. split; [exact Hy|]. split; [exact H1y|].
      exact (proj1 (eav_graph_proper M HM c w n B x y u u Exy (er_eq_refl M A u)) Hxu).
  - intros [x [y [Hx [Hy [H0x [H1y Exy]]]]]] [u [v [Hu [Hv [H2u [H3v Euv]]]]]].
    rewrite (eac_known_atomic true 0 2 assignment x u Hx Hu H0x H2u),
      (eac_known_atomic true 1 3 assignment y v Hy Hv H1y H3v).
    exact (eaa_member_proper M classic HM x y u v Exy Euv).
Qed.

Theorem eac_term_pattern_sound kind code assignment : er_order M code cap -> ~er_order M stride assignment ->
  eas_pattern_values M (eap_term_claim_pattern kind) fields numbers code -> ecs_truth M truths stride code assignment.
Proof.
  intros Hcode Ha Hpattern. apply (proj2 (proj2 (eac_term_pattern_meaning kind) code Hcode Hpattern assignment Ha)).
  exact (eac_term_meaning_valid kind code assignment Hcode Ha Hpattern).
Qed.
End Equality.

Theorem eac_term_axiom_sound M (classic : forall P : Prop, ~~P -> P) (HM : er_model M)
    cap D slots stride values truths c w n B z vlength tlength rho kind tag claim code assignment :
  er_zero M z -> ean_field M c w z D -> ent_tower_trace M c w n B ->
  ecs_term_table M cap D slots stride c w n B vlength values -> ecs_truth_table M cap D stride values tlength truths ->
  er_term_denote M rho claim code -> er_order M code cap -> ~er_order M stride assignment ->
  er_formula_denote M rho (eap_term_axiom_formula kind tag claim) -> ecs_truth M truths stride code assignment.
Proof.
  intros Hz Hhead Htrace Hvalues Htruths Hcode Hbound Ha Hax. pose (A := er_model_algebra M HM).
  destruct (er_term_total M A rho tag) as [a Htag].
  destruct (eac_context_native M classic HM _ _ _ (eap_term_context kind) true rho tag claim a code z
    Htag Hcode Hz Hax) as [fields [Hfields [_ Hclaim]]].
  exact (eac_term_pattern_sound M classic HM cap D slots stride values truths c w n B z vlength tlength fields (fun _ => z)
    Hz Hhead Htrace Hvalues Htruths Hfields kind code assignment Hbound Ha Hclaim).
Qed.

Print Assumptions eac_term_pattern_sound.
Print Assumptions eac_term_axiom_sound.
