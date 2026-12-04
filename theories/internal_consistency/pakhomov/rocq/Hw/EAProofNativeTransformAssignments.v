(** Bounded assignment agreement for cutoff renaming, with its actual
    Delta0 definition and closure under the concrete truncated updates. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics EANativeDenoteTactics
  EANativeOrder EANativePredecessor EANativeFieldSemantics EANativeFields EANativeRecoding
  EAProofSyntaxTransformTerm EAProofNativeTransformValues EAProofNativeTransformAssignmentsSyntax
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_rename_assignments M cap D depth left right :=
  (forall i v, er_order M i cap -> er_order M v D -> ~er_order M depth i ->
    (ean_field M left D i v <-> ean_field M right D i v)) /\
  (forall i j v, er_order M i cap -> er_order M j cap -> er_order M v D ->
    er_order M depth i -> er_successor M i j ->
    (ean_field M left D i v <-> ean_field M right D j v)).

Section DefinitionSemantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Opaque field_formula.

Lemma eant_rename_low_denote rho tcap tD td tl tr cap D depth left right :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho td depth ->
  er_term_denote M rho tl left -> er_term_denote M rho tr right ->
  (er_formula_denote M rho (eant_rename_low_formula tcap tD td tl tr) <->
   forall i v, er_order M i cap -> er_order M v D -> ~er_order M depth i ->
     (ean_field M left D i v <-> ean_field M right D i v)).
Proof.
  intros HC HD Hd Hl Hr. unfold eant_rename_low_formula.
  repeat first [progress (setoid_rewrite (enc_bounded_forall_denote M A _ _ _ cap); [|eant_eval A])
    |progress (setoid_rewrite (enc_bounded_forall_denote M A _ _ _ D); [|eant_eval A])].
  setoid_rewrite enc_imp_denote.
  setoid_rewrite enc_not_denote.
  setoid_rewrite (er_iff_denote M classic).
  setoid_rewrite (er_le_values M A _ _ _ depth _) ; [| eant_eval A | eant_eval A].
  repeat first [progress (setoid_rewrite (ean_field_denote M classic A _ _ _ _ _ left D _ _) at 1;
      [|eant_eval A|eant_eval A|eant_eval A|eant_eval A])
    |progress (setoid_rewrite (ean_field_denote M classic A _ _ _ _ _ right D _ _) at 1;
      [|eant_eval A|eant_eval A|eant_eval A|eant_eval A])].
  cbn [er_extend]. split; intros H i v Hi Hv; apply H; assumption.
Qed.

Lemma eant_rename_high_denote rho tcap tD td tl tr cap D depth left right :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho td depth ->
  er_term_denote M rho tl left -> er_term_denote M rho tr right ->
  (er_formula_denote M rho (eant_rename_high_formula tcap tD td tl tr) <->
   forall i j v, er_order M i cap -> er_order M j cap -> er_order M v D ->
     er_order M depth i -> er_successor M i j ->
     (ean_field M left D i v <-> ean_field M right D j v)).
Proof.
  intros HC HD Hd Hl Hr. unfold eant_rename_high_formula.
  repeat first [progress (setoid_rewrite (enc_bounded_forall_denote M A _ _ _ cap); [|eant_eval A])
    |progress (setoid_rewrite (enc_bounded_forall_denote M A _ _ _ D); [|eant_eval A])].
  setoid_rewrite enc_imp_denote.
  setoid_rewrite (er_iff_denote M classic).
  setoid_rewrite (er_and_denote M classic).
  setoid_rewrite (er_le_values M A _ _ _ depth _) ; [| eant_eval A | eant_eval A].
  setoid_rewrite (ean_successor_variables M A).
  repeat first [progress (setoid_rewrite (ean_field_denote M classic A _ _ _ _ _ left D _ _) at 1;
      [|eant_eval A|eant_eval A|eant_eval A|eant_eval A])
    |progress (setoid_rewrite (ean_field_denote M classic A _ _ _ _ _ right D _ _) at 1;
      [|eant_eval A|eant_eval A|eant_eval A|eant_eval A])].
  cbn [er_extend]. split.
  - intros H i j v Hi Hj Hv Hdi Hij. apply (H i Hi j Hj v Hv); tauto.
  - intros H i Hi j Hj v Hv [Hdi Hij]. apply H; assumption.
Qed.

Theorem eant_rename_assignments_denote rho tcap tD td tl tr cap D depth left right :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho td depth ->
  er_term_denote M rho tl left -> er_term_denote M rho tr right ->
  (er_formula_denote M rho (eant_rename_assignments_formula tcap tD td tl tr) <->
   eant_rename_assignments M cap D depth left right).
Proof.
  intros HC HD Hd Hl Hr. unfold eant_rename_assignments_formula, eant_rename_assignments.
  rewrite (er_and_denote M classic), (eant_rename_low_denote rho tcap tD td tl tr cap D depth left right HC HD Hd Hl Hr),
    (eant_rename_high_denote rho tcap tD td tl tr cap D depth left right HC HD Hd Hl Hr). reflexivity.
Qed.

Theorem eant_rename_assignments_template_denote cap D depth left right :
  er_formula_denote M (er_extend M right (er_extend M left (er_extend M depth (enc_values M [cap;D]))))
    eant_rename_assignments_template <-> eant_rename_assignments M cap D depth left right.
Proof. unfold eant_rename_assignments_template. apply eant_rename_assignments_denote; eant_eval A. Qed.

Theorem eant_rename_assignments_depth_proper cap D depth next left right :
  er_equality M depth next ->
  (eant_rename_assignments M cap D depth left right <-> eant_rename_assignments M cap D next left right).
Proof.
  intro E. rewrite <- (eant_rename_assignments_template_denote cap D depth left right),
    <- (eant_rename_assignments_template_denote cap D next left right).
  apply er_formula_valuation_proper; [exact A|]. intros [|[|[|i]]]; assumption || apply er_eq_refl, A.
Qed.

End DefinitionSemantics.

Section Updates.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Variables cap D slots stride k : er_carrier M.
Hypothesis Hslots : ~er_order M slots cap.
Hypothesis Hkslots : er_successor M k slots.
Hypothesis Hcapacity : ecs_capacity M D k stride.

Lemma eant_assignment_live i : er_order M i cap -> ~er_order M slots i.
Proof. intros Hi Hbad. exact (Hslots (ean_order_transitive M classic HM slots i cap Hbad Hi)). Qed.

Lemma eant_push_same_head left right left' right' x i v : er_zero M i -> ~er_order M D x ->
  ecs_truncated_push M left D stride x left' -> ecs_truncated_push M right D stride x right' ->
  (ean_field M left' D i v <-> ean_field M right' D i v).
Proof.
  intros Hi Hx HL HR.
  pose proof (ecs_truncated_push_first M classic HM left D stride x left' i Hi Hx HL) as Hleft.
  pose proof (ecs_truncated_push_first M classic HM right D stride x right' i Hi Hx HR) as Hright.
  split; intro Hv.
  - exact (enc_field_output M classic HM right' D i x v
      (ean_field_unique M classic HM left' D i x v Hleft Hv) Hright).
  - exact (enc_field_output M classic HM left' D i x v
      (ean_field_unique M classic HM right' D i x v Hright Hv) Hleft).
Qed.

Theorem eant_rename_assignments_push depth next left right left' right' x :
  er_successor M depth next -> eant_rename_assignments M cap D depth left right -> ~er_order M D x ->
  ecs_truncated_push M left D stride x left' -> ecs_truncated_push M right D stride x right' ->
  eant_rename_assignments M cap D next left' right'.
Proof.
  intros Hnext [Hlow Hhigh] Hx HL HR. split.
  - intros i v Hi Hv Hbelow. destruct (ean_predecessor_cases M classic HM i) as [Hz|[pre [Hpre Hpi]]].
    + exact (eant_push_same_head left right left' right' x i v Hz Hx HL HR).
    + rewrite (ecs_truncated_push_access M classic HM left D stride x left' k slots pre i v
        Hkslots Hcapacity Hpi (eant_assignment_live i Hi) Hx HL),
        (ecs_truncated_push_access M classic HM right D stride x right' k slots pre i v
        Hkslots Hcapacity Hpi (eant_assignment_live i Hi) Hx HR).
      apply (Hlow pre v (ean_order_transitive M classic HM pre i cap Hpre Hi) Hv).
      intro Hbad. exact (Hbelow (proj1 (ean_successor_order M classic HM depth pre next i Hnext Hpi) Hbad)).
  - intros i j v Hi Hj Hv Habove Hij.
    destruct (ean_predecessor_cases M classic HM i) as [Hz|[pre [Hpre Hpi]]].
    + exfalso. apply (ean_successor_strict M classic HM depth next Hnext).
      exact (ean_order_transitive M classic HM next i depth Habove (ean_zero_le M classic HM i depth Hz)).
    + rewrite (ecs_truncated_push_access M classic HM left D stride x left' k slots pre i v
        Hkslots Hcapacity Hpi (eant_assignment_live i Hi) Hx HL),
        (ecs_truncated_push_access M classic HM right D stride x right' k slots i j v
        Hkslots Hcapacity Hij (eant_assignment_live j Hj) Hx HR).
      exact (Hhigh pre i v (ean_order_transitive M classic HM pre i cap Hpre Hi) Hi Hv
        (proj2 (ean_successor_order M classic HM depth pre next i Hnext Hpi) Habove) Hpi).
Qed.

Theorem eant_rename_assignments_zero z left right x : er_zero M z -> ~er_order M D x ->
  ecs_truncated_push M left D stride x right -> eant_rename_assignments M cap D z left right.
Proof.
  intros Hz Hx Hpush. split.
  - intros i v Hi Hv Hbad. exfalso. exact (Hbad (ean_zero_le M classic HM z i Hz)).
  - intros i j v Hi Hj Hv _ Hij. symmetry.
    exact (ecs_truncated_push_access M classic HM left D stride x right k slots i j v
      Hkslots Hcapacity Hij (eant_assignment_live j Hj) Hx Hpush).
Qed.

Theorem eant_rename_assignments_one z unit base outer direct inner subset x :
  er_zero M z -> er_successor M z unit -> ~er_order M D subset -> ~er_order M D x ->
  ecs_truncated_push M base D stride subset outer ->
  ecs_truncated_push M base D stride x direct -> ecs_truncated_push M outer D stride x inner ->
  eant_rename_assignments M cap D unit direct inner.
Proof.
  intros Hz Hunit Hsubset Hx Houter Hdirect Hinner.
  exact (eant_rename_assignments_push z unit base outer direct inner x Hunit
    (eant_rename_assignments_zero z base outer subset Hz Hsubset Houter) Hx Hdirect Hinner).
Qed.

End Updates.
Print Assumptions eant_rename_assignments_denote.
Print Assumptions eant_rename_assignments_template_denote.
Print Assumptions eant_rename_assignments_depth_proper.
Print Assumptions eant_rename_assignments_push.
Print Assumptions eant_rename_assignments_zero.
Print Assumptions eant_rename_assignments_one.
