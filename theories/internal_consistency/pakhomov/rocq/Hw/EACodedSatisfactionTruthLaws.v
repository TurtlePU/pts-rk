(** Exact Boolean lookup laws for the five original H constructors.
    Typed parsing excludes alternative raw word splits. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories BinaryCodec EARelationalSemantics EARelationalModelLaws
  EANativeOrder EAAckermannBits EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofNativePatterns EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping
  EAProofNativeSyntaxTags EAProofNativeSyntaxDeterminacy
  EACodedSatisfactionAssignments EACodedSatisfactionAccess EACodedSatisfactionConstructorValues
  EACodedSatisfactionTruthRows EACodedSatisfactionTables EACodedSatisfactionTruncationSemantics.
Import ListNotations.
Unset Implicit Arguments.

Definition ecs_truth_component M kind cap D stride values truths code assignment := match kind with
  | EAS_Eq => ecs_atomic_row M false cap D stride values code assignment
  | EAS_Mem => ecs_atomic_row M true cap D stride values code assignment
  | EAS_Imp => ecs_imp_row M cap stride truths code assignment
  | EAS_Not => ecs_not_row M cap stride truths code assignment
  | EAS_All => ecs_all_row M cap D stride truths code assignment end.
Definition ecs_quantified_truth M D stride truths child assignment := forall x,
  ~er_order M D x -> exists b, ~er_order M stride b /\
    ecs_truncated_push M assignment D stride x b /\ ecs_truth M truths stride child b.

Section Laws.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_truth_component_constructor kind cap D stride values truths code assignment :
  ecs_truth_component M kind cap D stride values truths code assignment ->
  exists a b, ecs_formula_constructor M kind a b code.
Proof.
  destruct kind; cbn [ecs_truth_component ecs_formula_constructor].
  - intros (a & Ha & b & Hb & x & Hx & y & Hy & Hca & Hcb & [Hg Htyped] & Hrest). now exists a,b.
  - intros (a & Ha & b & Hb & x & Hx & y & Hy & Hca & Hcb & [Hg Htyped] & Hrest). now exists a,b.
  - intros (a & Ha & b & Hb & Hca & Hcb & [Hg Htyped] & Hrest). now exists a,b.
  - intros (a & Ha & Hca & [Hg Htyped] & Hrest). now exists a,a.
  - intros (a & Ha & Hca & [Hg Htyped] & Hrest). now exists a,a.
Qed.

Lemma ecs_truth_row_components cap D stride values truths code assignment :
  ecs_truth_row M cap D stride values truths code assignment <->
  exists kind, ecs_truth_component M kind cap D stride values truths code assignment.
Proof.
  split.
  - intros [H|[H|[H|[H|H]]]]; [exists EAS_Eq|exists EAS_Mem|exists EAS_Imp|exists EAS_Not|exists EAS_All]; exact H.
  - intros [kind H]. destruct kind; [left|right;left|right;right;left|right;right;right;left|right;right;right;right]; exact H.
Qed.

Theorem ecs_truth_row_selected kind a b cap D stride values truths code assignment :
  ecs_formula_constructor M kind a b code ->
  (ecs_truth_row M cap D stride values truths code assignment <->
   ecs_truth_component M kind cap D stride values truths code assignment).
Proof.
  intro Hg. rewrite ecs_truth_row_components. split.
  - intros [other H]. destruct (ecs_truth_component_constructor other cap D stride values truths code assignment H)
      as [x [y Hother]].
    pose proof (ecs_formula_kind_unique M classic HM kind other a b x y code Hg Hother) as E.
    now subst other.
  - intro H. now exists kind.
Qed.

Theorem ecs_truth_table_component kind a b cap D stride values truths length code assignment :
  ecs_truth_table M cap D stride values length truths -> er_order M code cap -> ~er_order M stride assignment ->
  ecs_formula_constructor M kind a b code ->
  (ecs_truth M truths stride code assignment <->
   ecs_truth_component M kind cap D stride values truths code assignment).
Proof.
  intros [_ Htable] Hcode Ha Hg. rewrite (Htable code assignment Hcode Ha),
    (ecs_truth_row_denote M classic HM cap D stride values truths code assignment).
  exact (ecs_truth_row_selected kind a b cap D stride values truths code assignment Hg).
Qed.

Lemma ecs_child_cap child code cap : ~er_order M code child -> er_order M code cap -> er_order M child cap.
Proof. intros Hchild Hcode. exact (ean_order_transitive M classic HM child code cap
  (ecs_strict_weak M classic HM child code Hchild) Hcode). Qed.

Lemma ecs_atomic_injective (membership : bool) a b a' b' code : eas_h_typed M true a -> eas_h_typed M true a' ->
  eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) a b code ->
  eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) a' b' code ->
  er_equality M a a' /\ er_equality M b b'.
Proof. destruct membership; [apply (eas_h_mem_injective_values M classic HM)|apply (eas_h_eq_injective_values M classic HM)]. Qed.

Lemma ecs_atomic_children (membership : bool) a b code :
  eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) a b code ->
  ~er_order M code a /\ ~er_order M code b.
Proof.
  intro H. destruct membership.
  - split.
    + apply (eas_binary_child_strict M classic HM 0 (EAPFixed (Atom 2))
        (EAPFork (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1))) a b code);
        [right; apply EAWCodeRight, EAWCodeLeft, EAWCodeHere|exact H].
    + apply (eas_binary_child_strict M classic HM 1 (EAPFixed (Atom 2))
        (EAPFork (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1))) a b code);
        [right; apply EAWCodeRight, EAWCodeRight, EAWCodeHere|exact H].
  - split.
    + apply (eas_binary_child_strict M classic HM 0 (EAPFixed (Atom 0))
        (EAPFork (EAPCode 0) (EAPCode 1)) a b code); [right; apply EAWCodeLeft, EAWCodeHere|exact H].
    + apply (eas_binary_child_strict M classic HM 1 (EAPFixed (Atom 0))
        (EAPFork (EAPCode 0) (EAPCode 1)) a b code); [right; apply EAWCodeRight, EAWCodeHere|exact H].
Qed.

Lemma ecs_atomic_value_proper (membership : bool) x x' y y' : er_equality M x x' -> er_equality M y y' ->
  ((if membership then eaa_member M x y else er_equality M x y) <->
   (if membership then eaa_member M x' y' else er_equality M x' y')).
Proof.
  intros Ex Ey. destruct membership; [exact (eaa_member_proper M classic HM x x' y y' Ex Ey)|]. split; intro H.
  - exact (er_eq_trans M A x' x y' (er_eq_sym M A x x' Ex) (er_eq_trans M A x y y' H Ey)).
  - exact (er_eq_trans M A x x' y Ex (er_eq_trans M A x' y' y H (er_eq_sym M A y y' Ey))).
Qed.

Theorem ecs_truth_table_atomic (membership : bool) cap D stride values truths length a b code assignment x y :
  ecs_truth_table M cap D stride values length truths -> er_order M code cap -> ~er_order M stride assignment ->
  eas_h_typed M true a -> eas_h_typed M true b ->
  eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) a b code ->
  ~er_order M D x -> ~er_order M D y ->
  ecs_value M values D stride a assignment x -> ecs_value M values D stride b assignment y ->
  (ecs_truth M truths stride code assignment <->
   (if membership then eaa_member M x y else er_equality M x y)).
Proof.
  intros Htable Hcode Ha HtypedA HtypedB Hg Hx Hy Hax Hby.
  pose (kind := if membership then EAS_Mem else EAS_Eq).
  assert (Hkind : ecs_formula_constructor M kind a b code) by (destruct membership; exact Hg).
  rewrite (ecs_truth_table_component kind a b cap D stride values truths length code assignment Htable Hcode Ha Hkind).
  assert (Ecomponent : ecs_truth_component M kind cap D stride values truths code assignment =
    ecs_atomic_row M membership cap D stride values code assignment) by (destruct membership; reflexivity).
  rewrite Ecomponent.
  split.
  - intros (a' & Ha' & b' & Hb' & u & Hu & v & Hv & Hca & Hcb & [Hg' [Hta' Htb']] & HuD & HvD & Havu & Hbav & Htest).
    destruct (ecs_atomic_injective membership a' b' a b code Hta' HtypedA Hg' Hg) as [Ea Eb].
    pose proof (proj1 (ecs_value_proper M classic HM values D stride a' a assignment assignment u u Ea
      (er_eq_refl M A assignment) (er_eq_refl M A u)) Havu) as Hau.
    pose proof (proj1 (ecs_value_proper M classic HM values D stride b' b assignment assignment v v Eb
      (er_eq_refl M A assignment) (er_eq_refl M A v)) Hbav) as Hbv.
    exact (proj1 (ecs_atomic_value_proper membership u x v y
      (ecs_value_unique M classic HM values D stride a assignment u x Hau Hax)
      (ecs_value_unique M classic HM values D stride b assignment v y Hbv Hby)) Htest).
  - intro Htest. destruct (ecs_atomic_children membership a b code Hg) as [Hca Hcb].
    exists a. split; [exact (ecs_child_cap a code cap Hca Hcode)|].
    exists b. split; [exact (ecs_child_cap b code cap Hcb Hcode)|].
    exists x. split; [exact (ecs_strict_weak M classic HM x D Hx)|].
    exists y. split; [exact (ecs_strict_weak M classic HM y D Hy)|]. repeat first [assumption|split].
Qed.

Theorem ecs_truth_table_eq cap D stride values truths length a b code assignment x y :
  ecs_truth_table M cap D stride values length truths -> er_order M code cap -> ~er_order M stride assignment ->
  eas_h_typed M true a -> eas_h_typed M true b -> eas_binary_graph M eap_eq_pattern a b code ->
  ~er_order M D x -> ~er_order M D y ->
  ecs_value M values D stride a assignment x -> ecs_value M values D stride b assignment y ->
  (ecs_truth M truths stride code assignment <-> er_equality M x y).
Proof. apply (ecs_truth_table_atomic false). Qed.
Theorem ecs_truth_table_mem cap D stride values truths length a b code assignment x y :
  ecs_truth_table M cap D stride values length truths -> er_order M code cap -> ~er_order M stride assignment ->
  eas_h_typed M true a -> eas_h_typed M true b -> eas_binary_graph M eap_mem_pattern a b code ->
  ~er_order M D x -> ~er_order M D y ->
  ecs_value M values D stride a assignment x -> ecs_value M values D stride b assignment y ->
  (ecs_truth M truths stride code assignment <-> eaa_member M x y).
Proof. apply (ecs_truth_table_atomic true). Qed.

Theorem ecs_truth_table_imp cap D stride values truths length a b code assignment :
  ecs_truth_table M cap D stride values length truths -> er_order M code cap -> ~er_order M stride assignment ->
  eas_h_typed M false a -> eas_h_typed M false b -> eas_binary_graph M eap_imp_pattern a b code ->
  (ecs_truth M truths stride code assignment <->
   (ecs_truth M truths stride a assignment -> ecs_truth M truths stride b assignment)).
Proof.
  intros Htable Hcode Ha HtypedA HtypedB Hg.
  rewrite (ecs_truth_table_component EAS_Imp a b cap D stride values truths length code assignment Htable Hcode Ha Hg).
  change (ecs_imp_row M cap stride truths code assignment <->
    (ecs_truth M truths stride a assignment -> ecs_truth M truths stride b assignment)). split.
  - intros (a' & Ha' & b' & Hb' & Hca & Hcb & [Hg' [Hta' Htb']] & Himp).
    destruct (eas_h_imp_injective_values M classic HM a' b' a b code Hta' HtypedA Hg' Hg) as [Ea Eb].
    rewrite (ecs_truth_proper M classic HM truths stride a' a assignment assignment Ea (er_eq_refl M A assignment)),
      (ecs_truth_proper M classic HM truths stride b' b assignment assignment Eb (er_eq_refl M A assignment)) in Himp.
    exact Himp.
  - intro Himp. assert (Hca : ~er_order M code a).
    { apply (eas_binary_child_strict M classic HM 0 (EAPFixed (Atom 4))
        (EAPFork (EAPCode 0) (EAPCode 1)) a b code); [right; apply EAWCodeLeft, EAWCodeHere|exact Hg]. }
    assert (Hcb : ~er_order M code b).
    { apply (eas_binary_child_strict M classic HM 1 (EAPFixed (Atom 4))
        (EAPFork (EAPCode 0) (EAPCode 1)) a b code); [right; apply EAWCodeRight, EAWCodeHere|exact Hg]. }
    exists a. split; [exact (ecs_child_cap a code cap Hca Hcode)|].
    exists b. split; [exact (ecs_child_cap b code cap Hcb Hcode)|]. repeat first [assumption|split].
Qed.

Theorem ecs_truth_table_not cap D stride values truths length a code assignment :
  ecs_truth_table M cap D stride values length truths -> er_order M code cap -> ~er_order M stride assignment ->
  eas_h_typed M false a -> eas_unary_graph M eap_not_pattern a code ->
  (ecs_truth M truths stride code assignment <-> ~ecs_truth M truths stride a assignment).
Proof.
  intros Htable Hcode Ha Htyped Hg.
  rewrite (ecs_truth_table_component EAS_Not a a cap D stride values truths length code assignment Htable Hcode Ha Hg).
  change (ecs_not_row M cap stride truths code assignment <-> ~ecs_truth M truths stride a assignment). split.
  - intros (a' & Ha' & Hca & [Hg' Hta'] & Hnot).
    rewrite (ecs_truth_proper M classic HM truths stride a' a assignment assignment
      (ecs_unary_graph_injective M classic HM [Atom 5] a' a code Hg' Hg) (er_eq_refl M A assignment)) in Hnot.
    exact Hnot.
  - intro Hnot. assert (Hca : ~er_order M code a).
    { apply (eas_unary_child_strict M classic HM (EAPFixed (Atom 5)) (EAPCode 0) a code);
        [right; apply EAWCodeHere|exact Hg]. }
    exists a. split; [exact (ecs_child_cap a code cap Hca Hcode)|]. auto.
Qed.

Theorem ecs_truth_table_all_exists cap D stride values truths length a code assignment :
  ecs_truth_table M cap D stride values length truths -> er_order M code cap -> ~er_order M stride assignment ->
  eas_h_typed M false a -> eas_unary_graph M eap_all_pattern a code ->
  (ecs_truth M truths stride code assignment <-> ecs_quantified_truth M D stride truths a assignment).
Proof.
  intros Htable Hcode Ha Htyped Hg.
  rewrite (ecs_truth_table_component EAS_All a a cap D stride values truths length code assignment Htable Hcode Ha Hg).
  change (ecs_all_row M cap D stride truths code assignment <-> ecs_quantified_truth M D stride truths a assignment).
  split.
  - intros (a' & Ha' & Hca & [Hg' Hta'] & Hall).
    pose proof (ecs_unary_graph_injective M classic HM [Atom 6] a' a code Hg' Hg) as Ea.
    intros x Hx. destruct (Hall x (ecs_strict_weak M classic HM x D Hx) Hx) as [b [Hb [Hbs [Hpush Htruth]]]].
    exists b. split; [exact Hbs|]. split; [exact Hpush|].
    exact (proj1 (ecs_truth_proper M classic HM truths stride a' a b b Ea (er_eq_refl M A b)) Htruth).
  - intro Hall. assert (Hca : ~er_order M code a).
    { apply (eas_unary_child_strict M classic HM (EAPFixed (Atom 6)) (EAPCode 0) a code);
        [right; apply EAWCodeHere|exact Hg]. }
    exists a. split; [exact (ecs_child_cap a code cap Hca Hcode)|]. split; [exact Hca|]. split; [auto|].
    intros x _ Hx. destruct (Hall x Hx) as [b [Hb [Hpush Htruth]]]. exists b.
    split; [exact (ecs_strict_weak M classic HM b stride Hb)|]. auto.
Qed.

End Laws.

Print Assumptions ecs_truth_table_eq.
Print Assumptions ecs_truth_table_mem.
Print Assumptions ecs_truth_table_imp.
Print Assumptions ecs_truth_table_not.
Print Assumptions ecs_truth_table_all_exists.
