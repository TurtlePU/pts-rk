(** Explicit bounded assignment agreement for subst0, including arbitrary
    raw replacement codes. Their completed-table value supplies the base
    assignment; H typing is needed only if that replacement is used. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeCodingSyntax
  EANativeEvalTactics EANativeFieldSemantics EANativeFields EANativeRecoding
  EAProofSyntaxTransformTerm EAProofNativeTransformValues
  EAProofNativeTransformAssignmentsSyntax EAProofNativeTransformAssignments EAProofNativeLiftAssignments
  EACodedSatisfactionAccess EACodedSatisfactionRowsSyntax EACodedSatisfactionConstructorValues
  EACodedSatisfactionTruncationSemantics EACodedSatisfactionTruncation.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_replacement_field_formula cap D stride values replacement base depth left :=
  Imp (le depth cap) (bounded_forall D
    (Iff (field_formula (ren_term S left) (ren_term S D) (ren_term S depth) (Var 0))
      (ecs_value_formula (ren_term S values) (ren_term S D) (ren_term S stride)
        (ren_term S replacement) (ren_term S base) (Var 0)))).
Definition eant_substitution_assignments_formula cap D stride values replacement base depth left right :=
  And (eant_rename_assignments_formula cap D depth right left)
    (And (eant_replacement_field_formula cap D stride values replacement base depth left)
      (eant_lift_assignments_formula cap D depth base right)).
Definition eant_substitution_assignments_template := eant_substitution_assignments_formula
  (Var 3) (Var 4) (Var 5) (Var 6) (Var 7) (Var 8) (Var 2) (Var 1) (Var 0).
Definition eant_replacement_field M cap D stride values replacement base depth left :=
  er_order M depth cap -> forall v, er_order M v D ->
    (ean_field M left D depth v <-> ecs_value M values D stride replacement base v).
Definition eant_substitution_assignments M cap D stride values replacement base depth left right :=
  eant_rename_assignments M cap D depth right left /\
  eant_replacement_field M cap D stride values replacement base depth left /\
  eant_lift_assignments M cap D depth base right.

Theorem eant_substitution_assignments_delta0 : delta0b TEA eant_substitution_assignments_template = true.
Proof. reflexivity. Qed.
Theorem eant_substitution_assignments_scoped : scoped 9 eant_substitution_assignments_template = true.
Proof. reflexivity. Qed.

Section Denotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Opaque field_formula ecs_value_formula.

Theorem eant_replacement_field_denote rho tcap tD ts tv tt tb td tl cap D stride values replacement base depth left :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho ts stride ->
  er_term_denote M rho tv values -> er_term_denote M rho tt replacement -> er_term_denote M rho tb base ->
  er_term_denote M rho td depth -> er_term_denote M rho tl left ->
  (er_formula_denote M rho (eant_replacement_field_formula tcap tD ts tv tt tb td tl) <->
    eant_replacement_field M cap D stride values replacement base depth left).
Proof.
  intros HC HD HS HV HT HB Hd HL. unfold eant_replacement_field_formula, eant_replacement_field.
  change ((er_formula_denote M rho (le td tcap) ->
    er_formula_denote M rho (bounded_forall tD
      (Iff (field_formula (ren_term S tl) (ren_term S tD) (ren_term S td) (Var 0))
        (ecs_value_formula (ren_term S tv) (ren_term S tD) (ren_term S ts)
          (ren_term S tt) (ren_term S tb) (Var 0))))) <->
    (er_order M depth cap -> forall v, er_order M v D ->
      (ean_field M left D depth v <-> ecs_value M values D stride replacement base v))).
  rewrite (er_le_values M A rho td tcap depth cap Hd HC), (enc_bounded_forall_denote M A rho tD _ D HD).
  assert (E : forall v, er_formula_denote M (er_extend M v rho)
      (Iff (field_formula (ren_term S tl) (ren_term S tD) (ren_term S td) (Var 0))
        (ecs_value_formula (ren_term S tv) (ren_term S tD) (ren_term S ts)
          (ren_term S tt) (ren_term S tb) (Var 0))) <->
      (ean_field M left D depth v <-> ecs_value M values D stride replacement base v)).
  { intro v. rewrite (er_iff_denote M classic),
      (ean_field_denote M classic A (er_extend M v rho) (ren_term S tl) (ren_term S tD) (ren_term S td) (Var 0)
        left D depth v ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (ecs_value_denote M classic HM (er_extend M v rho) (ren_term S tv) (ren_term S tD) (ren_term S ts)
        (ren_term S tt) (ren_term S tb) (Var 0) values D stride replacement base v
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
    reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eant_substitution_assignments_denote cap D stride values replacement base depth left right :
  er_formula_denote M (er_extend M right (er_extend M left (er_extend M depth
    (enc_values M [cap;D;stride;values;replacement;base])))) eant_substitution_assignments_template <->
  eant_substitution_assignments M cap D stride values replacement base depth left right.
Proof.
  pose (rho := er_extend M right (er_extend M left (er_extend M depth
    (enc_values M [cap;D;stride;values;replacement;base])))). fold rho.
  unfold eant_substitution_assignments_template, eant_substitution_assignments_formula, eant_substitution_assignments.
  rewrite !(er_and_denote M classic),
    (eant_rename_assignments_denote M classic HM rho (Var 3) (Var 4) (Var 2) (Var 0) (Var 1)
      cap D depth right left ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    (eant_replacement_field_denote rho (Var 3) (Var 4) (Var 5) (Var 6) (Var 7) (Var 8) (Var 2) (Var 1)
      cap D stride values replacement base depth left
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)
      ltac:(enc_eval A) ltac:(enc_eval A)),
    (eant_lift_assignments_denote M classic HM rho (Var 3) (Var 4) (Var 2) (Var 8) (Var 0)
      cap D depth base right ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  reflexivity.
Qed.

Theorem eant_substitution_assignments_witness cap D stride values replacement base :
  exists q rhoE, delta0b TEA q = true /\ forall depth left right,
    er_formula_denote M (er_extend M right (er_extend M left (er_extend M depth rhoE))) q <->
      eant_substitution_assignments M cap D stride values replacement base depth left right.
Proof.
  exists eant_substitution_assignments_template,(enc_values M [cap;D;stride;values;replacement;base]).
  split; [exact eant_substitution_assignments_delta0|apply eant_substitution_assignments_denote].
Qed.

Theorem eant_substitution_assignments_depth_proper cap D stride values replacement base depth next left right :
  er_equality M depth next ->
  (eant_substitution_assignments M cap D stride values replacement base depth left right <->
    eant_substitution_assignments M cap D stride values replacement base next left right).
Proof.
  intro E. rewrite <- (eant_substitution_assignments_denote cap D stride values replacement base depth left right),
    <- (eant_substitution_assignments_denote cap D stride values replacement base next left right).
  apply er_formula_valuation_proper; [exact A|]. intros [|[|[|i]]]; assumption || apply er_eq_refl, A.
Qed.

Variables cap D slots stride k : er_carrier M.
Hypothesis Hslots : ~er_order M slots cap.
Hypothesis Hkslots : er_successor M k slots.
Hypothesis Hcapacity : ecs_capacity M D k stride.

Theorem eant_substitution_assignments_push values replacement base depth next left right left' right' x :
  er_successor M depth next -> eant_substitution_assignments M cap D stride values replacement base depth left right ->
  ~er_order M D x -> ecs_truncated_push M left D stride x left' -> ecs_truncated_push M right D stride x right' ->
  eant_substitution_assignments M cap D stride values replacement base next left' right'.
Proof.
  intros Hnext [Hrename [Hfield Hlift]] Hx HL HR. split.
  - exact (eant_rename_assignments_push M classic HM cap D slots stride k Hslots Hkslots Hcapacity
      depth next right left right' left' x Hnext Hrename Hx HR HL).
  - split.
    + intros Hnextcap v Hv. assert (Hdepthcap : er_order M depth cap).
      { exact (ean_order_transitive M classic HM depth next cap (ean_successor_le M classic HM depth next Hnext) Hnextcap). }
      assert (Hlive : ~er_order M slots next).
      { intro Hbad. exact (Hslots (ean_order_transitive M classic HM slots next cap Hbad Hnextcap)). }
      rewrite (ecs_truncated_push_access M classic HM left D stride x left' k slots depth next v
        Hkslots Hcapacity Hnext Hlive Hx HL). exact (Hfield Hdepthcap v Hv).
    + exact (eant_lift_assignments_push M classic HM cap D slots stride k depth next base right right' x
        Hslots Hkslots Hcapacity Hnext Hlift Hx HR).
Qed.

Theorem eant_substitution_assignments_zero values replacement base z value left :
  er_zero M z -> ~er_order M D value -> ecs_value M values D stride replacement base value ->
  ecs_truncated_push M base D stride value left ->
  eant_substitution_assignments M cap D stride values replacement base z left base.
Proof.
  intros Hz Hv Hvalue Hpush. split.
  - exact (eant_rename_assignments_zero M classic HM cap D slots stride k Hslots Hkslots Hcapacity
      z base left value Hz Hv Hpush).
  - split.
    + intros _ v Hvb. pose proof (ecs_truncated_push_first M classic HM base D stride value left z Hz Hv Hpush) as Hfield.
      split; intro H.
      * exact (proj1 (ecs_value_proper M classic HM values D stride replacement replacement base base value v
          (er_eq_refl M A replacement) (er_eq_refl M A base)
          (ean_field_unique M classic HM left D z value v Hfield H)) Hvalue).
      * exact (enc_field_output M classic HM left D z value v
          (ecs_value_unique M classic HM values D stride replacement base value v Hvalue H) Hfield).
    + exact (eant_lift_assignments_zero M classic HM cap D z base Hz).
Qed.

End Denotation.
Print Assumptions eant_substitution_assignments_witness.
Print Assumptions eant_substitution_assignments_depth_proper.
Print Assumptions eant_substitution_assignments_push.
Print Assumptions eant_substitution_assignments_zero.
