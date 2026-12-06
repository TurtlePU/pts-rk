(** Derived conjunction and existential truth for actual native H contexts.
    All witnesses use the fixed-capacity update relation. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingSyntax EANativeEvalTactics EAAckermannNumerals
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofPredicateDirectAxioms EAProofPredicateNumeral
  EAProofNativeAtomsValues EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeContextPatterns EAProofNativeContextTruth EACodedSatisfactionAccess
  EACodedSatisfactionTables EACodedSatisfactionTruncationSemantics.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint eann_pattern_bind p (fill : nat -> eap_pattern) := match p with
  | EAPCode i => fill i | EAPNatural i => EAPNatural i | EAPFixed tree => EAPFixed tree
  | EAPFork p q => EAPFork (eann_pattern_bind p fill) (eann_pattern_bind q fill) end.

Section DerivedTruth.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eann_pattern_bind_values p fill fields fields' numbers :
  (forall i c, eas_pattern_values M (fill i) fields numbers c <-> er_equality M c (fields' i)) ->
  forall c, eas_pattern_values M (eann_pattern_bind p fill) fields numbers c <->
    eas_pattern_values M p fields' numbers c.
Proof.
  intro H. induction p as [i|i|tree|p IHp q IHq]; intro c; cbn [eann_pattern_bind eas_pattern_values].
  - apply H.
  - reflexivity.
  - reflexivity.
  - setoid_rewrite IHp. setoid_rewrite IHq. reflexivity.
Qed.

Theorem eann_native_code_bound i p : eaw_code_occurs i p -> forall fields numbers c,
  eas_pattern_values M p fields numbers c -> er_order M (fields i) c.
Proof.
  intro Hp. induction Hp as [|p q Hp IH|p q Hp IH]; intros fields numbers c H.
  - exact (proj2 (er_order_proper M A (fields i) (fields i) c (fields i)
      (er_eq_refl M A (fields i)) H) (ean_order_reflexive M classic HM (fields i))).
  - destruct H as (a & b & Ha & Hb & Hfork & Hpa & Hqb).
    exact (ean_order_transitive M classic HM (fields i) a c (IH fields numbers a Hpa) Ha).
  - destruct H as (a & b & Ha & Hb & Hfork & Hpa & Hqb).
    exact (ean_order_transitive M classic HM (fields i) b c (IH fields numbers b Hqb) Hb).
Qed.

Lemma eann_unary_values pattern a c z : er_zero M z -> eas_unary_graph M pattern a c ->
  eas_pattern_values M pattern (fun _ => a) (fun _ => z) c.
Proof.
  intros Hz H. exact (proj1 (eas_pattern_values_denote M classic HM (enc_values M [a;c]) pattern
    (fun _ => Var 0) (fun _ => zero) (fun _ => a) (fun _ => z) (Var 1) c
    ltac:(intro; cbn beta; enc_eval A) ltac:(intro; exact Hz) ltac:(enc_eval A)) H).
Qed.
Lemma eann_binary_values pattern a b c z : er_zero M z -> eas_binary_graph M pattern a b c ->
  eas_pattern_values M pattern (fun i => match i with O => a | _ => b end) (fun _ => z) c.
Proof.
  intros Hz H. exact (proj1 (eas_pattern_values_denote M classic HM (enc_values M [a;b;c]) pattern
    (fun i => match i with O => Var 0 | _ => Var 1 end) (fun _ => zero)
    (fun i => match i with O => a | _ => b end) (fun _ => z) (Var 2) c
    ltac:(intros [|i]; cbn beta iota; enc_eval A) ltac:(intro; exact Hz) ltac:(enc_eval A)) H).
Qed.

Lemma eann_meaning_ext cap stride truths fields numbers sort p P Q :
  (forall a, P a <-> Q a) -> eac_truth_meaning M cap stride truths fields numbers sort p P ->
  eac_truth_meaning M cap stride truths fields numbers sort p Q.
Proof. intros E [Hp H]. split; [exact Hp|]. intros code Hcode Hp' a Ha. rewrite (H code Hcode Hp' a Ha), E. reflexivity. Qed.

Variables cap D stride values truths length : er_carrier M.
Variables fields numbers : nat -> er_carrier M.
Variable sort : nat -> bool.
Hypothesis Htable : ecs_truth_table M cap D stride values length truths.
Hypothesis Hholes : forall i, eas_h_typed M (sort i) (fields i).

Theorem eann_meaning_and p q P Q :
  eac_truth_meaning M cap stride truths fields numbers sort p P ->
  eac_truth_meaning M cap stride truths fields numbers sort q Q ->
  eac_truth_meaning M cap stride truths fields numbers sort (eap_pat_and p q) (fun a => P a /\ Q a).
Proof.
  intros Hp Hq. apply (eann_meaning_ext cap stride truths fields numbers sort _ (fun a => ~(P a -> ~Q a))).
  - intro a. split; [intro H; split; apply classic; tauto|tauto].
  - apply (eac_meaning_not M classic HM cap D stride values truths length fields numbers sort Htable Hholes).
    apply (eac_meaning_imp M classic HM cap D stride values truths length fields numbers sort Htable Hholes);
      [exact Hp|].
    exact (eac_meaning_not M classic HM cap D stride values truths length fields numbers sort Htable Hholes q Q Hq).
Qed.

Theorem eann_meaning_ex k p P : ecs_capacity M D k stride ->
  eac_truth_meaning M cap stride truths fields numbers sort p P ->
  eac_truth_meaning M cap stride truths fields numbers sort (eap_pat_ex p)
    (fun a => exists x b, ~er_order M D x /\ ecs_truncated_push M a D stride x b /\ P b).
Proof.
  intros Hcapacity Hp.
  apply (eann_meaning_ext cap stride truths fields numbers sort _
    (fun a => ~eac_quantifier M D stride (fun b => ~P b) a)).
  - intro a. split.
    + intro H. apply classic. intro Hnone. apply H. intros x Hx b Hpush HP.
      apply Hnone. exists x,b. auto.
    + intros (x & b & Hx & Hpush & HP) H. exact (H x Hx b Hpush HP).
  - apply (eac_meaning_not M classic HM cap D stride values truths length fields numbers sort Htable Hholes).
    apply (eac_meaning_all M classic HM cap D stride values truths length k fields numbers sort Htable Hcapacity Hholes).
    exact (eac_meaning_not M classic HM cap D stride values truths length fields numbers sort Htable Hholes p P Hp).
Qed.

End DerivedTruth.

Section NativeGraphs.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D stride values truths length : er_carrier M.
Hypothesis Htable : ecs_truth_table M cap D stride values length truths.

Theorem eann_and_table_truth a b code assignment : er_order M code cap -> ~er_order M stride assignment ->
  eas_h_typed M false a -> eas_h_typed M false b ->
  eas_binary_graph M (eap_pat_and (EAPCode 0) (EAPCode 1)) a b code ->
  (ecs_truth M truths stride code assignment <->
   ecs_truth M truths stride a assignment /\ ecs_truth M truths stride b assignment).
Proof.
  intros Hcode Ha Hta Htb Hg. destruct (er_zero_total M A) as [z Hz].
  pose (fields := fun i => match i with O => a | _ => b end).
  assert (Hholes : forall i, eas_h_typed M false (fields i)) by (intros [|i]; assumption).
  pose proof (eann_meaning_and M classic HM cap D stride values truths length fields (fun _ => z)
    (fun _ => false) Htable Hholes (EAPCode 0) (EAPCode 1) _ _
    (eac_meaning_hole M classic HM cap stride truths fields (fun _ => z) (fun _ => false) 0 eq_refl)
    (eac_meaning_hole M classic HM cap stride truths fields (fun _ => z) (fun _ => false) 1 eq_refl)) as [_ H].
  exact (H code Hcode (eann_binary_values M classic HM _ a b code z Hz Hg) assignment Ha).
Qed.

Theorem eann_ex_table_truth k a code assignment : ecs_capacity M D k stride ->
  er_order M code cap -> ~er_order M stride assignment -> eas_h_typed M false a ->
  eas_unary_graph M (eap_pat_ex (EAPCode 0)) a code ->
  (ecs_truth M truths stride code assignment <-> exists x b,
    ~er_order M D x /\ ecs_truncated_push M assignment D stride x b /\ ecs_truth M truths stride a b).
Proof.
  intros Hcapacity Hcode Ha Htyped Hg. destruct (er_zero_total M A) as [z Hz].
  pose proof (eann_meaning_ex M classic HM cap D stride values truths length (fun _ => a) (fun _ => z)
    (fun _ => false) Htable ltac:(intro; exact Htyped) k (EAPCode 0) _ Hcapacity
    (eac_meaning_hole M classic HM cap stride truths (fun _ => a) (fun _ => z) (fun _ => false) 0 eq_refl)) as [_ H].
  exact (H code Hcode (eann_unary_values M classic HM _ a code z Hz Hg) assignment Ha).
Qed.

End NativeGraphs.
Print Assumptions eann_pattern_bind_values.
Print Assumptions eann_meaning_and.
Print Assumptions eann_meaning_ex.
Print Assumptions eann_and_table_truth.
Print Assumptions eann_ex_table_truth.
