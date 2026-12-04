(** Relational values and atomic truth of finite H contexts in the actual
    coded tables. Hole codes and assigned values may be nonstandard. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeFieldSemantics EANativeTowerSemantics EAAckermannBits EAAckermannVBarSemantics
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofPredicateDirectAxioms
  EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxShapes EAProofNativeSyntaxTyping
  EAProofNativeContextPatterns EAProofNativeContextTruth EAProofNativeValueSelection
  EACodedSatisfactionAccess EACodedSatisfactionConstructorValues EACodedSatisfactionTerms
  EACodedSatisfactionTables EACodedSatisfactionTruthLaws.
Import ListNotations.
Unset Implicit Arguments.

Definition eac_value_meaning M cap D stride values fields numbers p (P : er_carrier M -> er_carrier M -> Prop) :=
  eac_h_pattern (fun _ => true) true p /\ forall code,
    er_order M code cap -> eas_pattern_values M p fields numbers code -> forall assignment,
    ~er_order M stride assignment -> forall value,
      (ecs_value M values D stride code assignment value <-> P assignment value).
Definition eac_vh_value M D c w n B (P : er_carrier M -> er_carrier M -> Prop) assignment value :=
  exists x, ~er_order M D x /\ P assignment x /\ eav_graph M c w n B x value.
Definition eac_atomic_value M (membership : bool) D (P Q : er_carrier M -> er_carrier M -> Prop) assignment :=
  exists x y, ~er_order M D x /\ ~er_order M D y /\ P assignment x /\ Q assignment y /\
    (if membership then eaa_member M x y else er_equality M x y).

Section Values.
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

Theorem eac_meaning_value_hole i : eac_value_meaning M cap D stride values fields numbers (EAPCode i)
  (fun a x => ecs_value M values D stride (fields i) a x).
Proof.
  split; [exact (EAC_Hole (fun _ => true) i)|]. intros code Hcode E assignment Ha value.
  exact (ecs_value_proper M classic HM values D stride code (fields i) assignment assignment value value E
    (er_eq_refl M A assignment) (er_eq_refl M A value)).
Qed.

Theorem eac_meaning_vh p P : eac_value_meaning M cap D stride values fields numbers p P ->
  eac_value_meaning M cap D stride values fields numbers (eap_pat_vh p) (eac_vh_value M D c w n B P).
Proof.
  intros [Hp Hsem]. split; [now apply EAC_Vh|]. intros code Hcode H assignment Ha value.
  destruct (eac_unary_parts M classic HM [Atom 2;Atom 0] p fields numbers code H) as [a [Hg Hpa]].
  assert (Hacap : er_order M a cap).
  { apply (ecs_child_cap M classic HM a code cap); [|exact Hcode].
    exact (eas_unary_child_strict M classic HM (EAPFixed (Atom 2))
      (EAPFork (EAPFixed (Atom 0)) (EAPCode 0)) a code
      (or_intror (EAWCodeRight 0 _ _ (EAWCodeHere 0))) Hg). }
  rewrite (eac_value_vh M classic HM cap D slots stride values c w n B z vlength code a assignment value
    Hz Hhead Htrace Hvalues Hcode Ha
    (eac_pattern_typed M classic HM (fun _ => true) true p Hp fields numbers a Hholes Hpa) Hg).
  unfold eac_vh_value. setoid_rewrite (Hsem a Hacap Hpa assignment Ha). reflexivity.
Qed.

Theorem eac_meaning_atomic (membership : bool) p q P Q :
  eac_value_meaning M cap D stride values fields numbers p P ->
  eac_value_meaning M cap D stride values fields numbers q Q ->
  eac_truth_meaning M cap stride truths fields numbers (fun _ => true)
    (if membership then eap_pat_mem p q else eap_pat_eq p q) (eac_atomic_value M membership D P Q).
Proof.
  intros [Hp HsemP] [Hq HsemQ]. split.
  - destruct membership; [apply EAC_Mem|apply EAC_Eq]; assumption.
  - intros code Hcode H assignment Ha.
    pose (tags := if membership then [Atom 2;Atom 0] else [Atom 0]).
    assert (Hpat : eas_pattern_values M (eas_tagged_pattern tags (EAPFork p q)) fields numbers code)
      by (destruct membership; exact H).
    destruct (eac_binary_parts M classic HM tags p q fields numbers code Hpat) as [a [b [Hg [Hpa Hqb]]]].
    assert (Hgraph : eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) a b code)
      by (destruct membership; exact Hg).
    destruct (ecs_atomic_children M classic HM membership a b code Hgraph) as [Hca Hcb].
    pose proof (ecs_child_cap M classic HM a code cap Hca Hcode) as Hacap.
    pose proof (ecs_child_cap M classic HM b code cap Hcb Hcode) as Hbcap.
    destruct (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values a assignment
      Hvalues Hacap Ha) as [u [Hu [Hau _]]],
      (ecs_term_table_values M classic HM cap D slots stride c w n B vlength values b assignment
      Hvalues Hbcap Ha) as [v [Hv [Hbv _]]].
    rewrite (ecs_truth_table_atomic M classic HM membership cap D stride values truths tlength a b code assignment u v
      Htruths Hcode Ha (eac_pattern_typed M classic HM (fun _ => true) true p Hp fields numbers a Hholes Hpa)
      (eac_pattern_typed M classic HM (fun _ => true) true q Hq fields numbers b Hholes Hqb) Hgraph Hu Hv Hau Hbv).
    split.
    + intro Htest. exists u,v. split; [exact Hu|]. split; [exact Hv|]. split.
      * exact (proj1 (HsemP a Hacap Hpa assignment Ha u) Hau).
      * split; [|exact Htest]. exact (proj1 (HsemQ b Hbcap Hqb assignment Ha v) Hbv).
    + intros [x [y [Hx [Hy [HP [HQ Htest]]]]]].
      exact (proj1 (ecs_atomic_value_proper M classic HM membership x u y v
        (ecs_value_unique M classic HM values D stride a assignment x u
          (proj2 (HsemP a Hacap Hpa assignment Ha x) HP) Hau)
        (ecs_value_unique M classic HM values D stride b assignment y v
          (proj2 (HsemQ b Hbcap Hqb assignment Ha y) HQ) Hbv)) Htest).
Qed.

End Values.

Section Bounds.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eac_pattern_hole_bound i p : eaw_code_occurs i p -> forall fields numbers code,
  eas_pattern_values M p fields numbers code -> er_order M (fields i) code.
Proof.
  intro Hpath. induction Hpath as [|p q Hpath IH|p q Hpath IH]; intros fields numbers code H.
  - exact (proj1 (er_order_proper M A code (fields i) code code H (er_eq_refl M A code))
      (ean_order_reflexive M classic HM code)).
  - destruct H as [a [b [Ha [Hb [_ [Hp Hq]]]]]].
    exact (ean_order_transitive M classic HM (fields i) a code (IH fields numbers a Hp) Ha).
  - destruct H as [a [b [Ha [Hb [_ [Hp Hq]]]]]].
    exact (ean_order_transitive M classic HM (fields i) b code (IH fields numbers b Hq) Hb).
Qed.
End Bounds.

Print Assumptions eac_meaning_vh.
Print Assumptions eac_meaning_atomic.
Print Assumptions eac_pattern_hole_bound.
