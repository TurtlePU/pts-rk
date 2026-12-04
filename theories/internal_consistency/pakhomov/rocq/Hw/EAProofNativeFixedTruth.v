(** Fixed quantifier-free H contexts in the actual packed satisfaction
    tables.  Field agreement is needed only for variables occurring in the
    finite context; all codes and assignments remain native model values. *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec BitAccess
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeFields
  EANativeFieldSemantics EANativeTowerSemantics EANativeFiniteSemantics EAAckermannNumerals
  EAAckermannModelCarrier EAAckermannNumeralsModel
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofNativeFixedSyntax EAProofNativePatterns EAProofNativeSyntaxPatterns
  EAProofNativeSyntaxTyping EACodedSatisfactionAssignments EACodedSatisfactionAccess
  EACodedSatisfactionTermLaws EACodedSatisfactionTerms EACodedSatisfactionTables EACodedSatisfactionTruthLaws.
Unset Implicit Arguments.

Inductive eann_qf : formula -> Prop :=
| EANN_QEq i j : eann_qf (Eq (Var i) (Var j))
| EANN_QMem i j : eann_qf (mem (Var i) (Var j))
| EANN_QImp p q : eann_qf p -> eann_qf q -> eann_qf (Imp p q)
| EANN_QNot p : eann_qf p -> eann_qf (Not p).

Lemma eann_qf_language p : eann_qf p -> formula_wf TH p = true.
Proof. intro H. induction H; cbn; now rewrite ?IHeann_qf, ?IHeann_qf1, ?IHeann_qf2. Qed.

Section FixedTruth.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Context (cap D slots stride values truths length tower width height B : er_carrier M)
  (z : eah_carrier M D).
Context (Hz : er_zero M (eah_value M D z)) (Hhead : ean_field M tower width (eah_value M D z) D)
  (Htower : ent_tower_trace M tower width height B)
  (Hvalues : ecs_term_table M cap D slots stride tower width height B length values)
  (Htruths : ecs_truth_table M cap D stride values length truths)
  (Hslots : ~er_order M slots cap).
Let N := eah_structure M tower width height B D z.
Let AN := eah_tower_algebra M classic HM tower width height B D z Hz Hhead Htower.

Definition eann_fields_agree assignment (rho : er_valuation N) p := forall i,
  occurs i p = true -> forall native_i, eaa_index_value M i native_i ->
    ean_field M assignment D native_i (eah_value M D (rho i)).

Lemma eann_fixed_variable_value i code assignment (rho : er_valuation N) :
  eann_fixed_value M (enc_term (Var i)) code -> er_order M code cap ->
  ecs_assignment M assignment D slots -> ~er_order M stride assignment ->
  (forall native_i, eaa_index_value M i native_i ->
    ean_field M assignment D native_i (eah_value M D (rho i))) ->
  ecs_value M values D stride code assignment (eah_value M D (rho i)).
Proof.
  intros Hcode Hcap HA Ha Hfield. destruct (eaa_index_value_total M HM i) as [ni Hi].
  apply (proj2 (ecs_term_table_var M classic HM cap D slots stride values tower width height B
    (eah_value M D z) length code assignment ni (eah_value M D (rho i))
    Hz Hhead Htower Hvalues Hslots Hcap HA Ha (eann_fixed_variable M classic HM i ni code Hi Hcode))).
  exact (Hfield ni Hi).
Qed.

Lemma eann_fixed_atomic_truth (membership : bool) i j code assignment (rho : er_valuation N) :
  eann_fixed_value M (enc_formula (if membership then mem (Var i) (Var j) else Eq (Var i) (Var j))) code ->
  er_order M code cap -> ecs_assignment M assignment D slots -> ~er_order M stride assignment ->
  eann_fields_agree assignment rho (if membership then mem (Var i) (Var j) else Eq (Var i) (Var j)) ->
  (ecs_truth M truths stride code assignment <->
   er_formula_denote N rho (if membership then mem (Var i) (Var j) else Eq (Var i) (Var j))).
Proof.
  intros Hcode Hcap HA Ha Hfields.
  destruct (eann_fixed_total M HM (enc_term (Var i))) as [a Hca],
    (eann_fixed_total M HM (enc_term (Var j))) as [b Hcb].
  assert (Hg : eas_binary_graph M (if membership then eap_mem_pattern else eap_eq_pattern) a b code).
  { apply (eann_fixed_binary M classic HM _ (enc_term (Var i)) (enc_term (Var j))
      (enc_formula (if membership then mem (Var i) (Var j) else Eq (Var i) (Var j))) a b code);
      try assumption. destruct membership; reflexivity. }
  destruct (ecs_atomic_children M classic HM membership a b code Hg) as [Hac Hbc].
  assert (Hva : ecs_value M values D stride a assignment (eah_value M D (rho i))).
  { apply (eann_fixed_variable_value i a assignment rho Hca
      (ecs_child_cap M classic HM a code cap Hac Hcap) HA Ha).
    apply Hfields. destruct membership; cbn [occurs occurs_term mem]; now rewrite Nat.eqb_refl. }
  assert (Hvb : ecs_value M values D stride b assignment (eah_value M D (rho j))).
  { apply (eann_fixed_variable_value j b assignment rho Hcb
      (ecs_child_cap M classic HM b code cap Hbc Hcap) HA Ha).
    apply Hfields. destruct membership; cbn [occurs occurs_term mem]; now rewrite Nat.eqb_refl, orb_true_r. }
  rewrite (ecs_truth_table_atomic M classic HM membership cap D stride values truths length a b code assignment
    (eah_value M D (rho i)) (eah_value M D (rho j)) Htruths Hcap Ha
    (eann_fixed_term_typed M classic HM (Var i) a eq_refl Hca)
    (eann_fixed_term_typed M classic HM (Var j) b eq_refl Hcb) Hg
    (eah_value_bound M D (rho i)) (eah_value_bound M D (rho j)) Hva Hvb).
  destruct membership; symmetry.
  - exact (eaan_member_variables M tower width height B D z AN rho i j).
  - exact (eaan_equal_variables M tower width height B D z AN rho i j).
Qed.

Theorem eann_fixed_qf_truth p : eann_qf p -> forall code assignment (rho : er_valuation N),
  eann_fixed_value M (enc_formula p) code -> er_order M code cap ->
  ecs_assignment M assignment D slots -> ~er_order M stride assignment ->
  eann_fields_agree assignment rho p ->
  (ecs_truth M truths stride code assignment <-> er_formula_denote N rho p).
Proof.
  intro Hqf. induction Hqf as [i j|i j|p q Hp IHp Hq IHq|p Hp IH];
    intros code assignment rho Hcode Hcap HA Ha Hfields.
  - exact (eann_fixed_atomic_truth false i j code assignment rho Hcode Hcap HA Ha Hfields).
  - exact (eann_fixed_atomic_truth true i j code assignment rho Hcode Hcap HA Ha Hfields).
  - destruct (eann_fixed_total M HM (enc_formula p)) as [a Hca],
      (eann_fixed_total M HM (enc_formula q)) as [b Hcb].
    pose proof (eann_fixed_binary M classic HM eap_imp_pattern (enc_formula p) (enc_formula q)
      (enc_formula (Imp p q)) a b code eq_refl Hca Hcb Hcode) as Hg.
    assert (Hac : ~er_order M code a).
    { apply (eas_binary_child_strict M classic HM 0 (EAPFixed (Atom 4))
        (EAPFork (EAPCode 0) (EAPCode 1)) a b code); [right; apply EAWCodeLeft, EAWCodeHere|exact Hg]. }
    assert (Hbc : ~er_order M code b).
    { apply (eas_binary_child_strict M classic HM 1 (EAPFixed (Atom 4))
        (EAPFork (EAPCode 0) (EAPCode 1)) a b code); [right; apply EAWCodeRight, EAWCodeHere|exact Hg]. }
    assert (HFp : eann_fields_agree assignment rho p).
    { intros i Hi. apply Hfields. cbn [occurs]. now rewrite Hi. }
    assert (HFq : eann_fields_agree assignment rho q).
    { intros i Hi. apply Hfields. cbn [occurs]. now rewrite Hi, orb_true_r. }
    rewrite (ecs_truth_table_imp M classic HM cap D stride values truths length a b code assignment
      Htruths Hcap Ha (eann_fixed_formula_typed M classic HM p a (eann_qf_language p Hp) Hca)
      (eann_fixed_formula_typed M classic HM q b (eann_qf_language q Hq) Hcb) Hg),
      (IHp a assignment rho Hca (ecs_child_cap M classic HM a code cap Hac Hcap) HA Ha HFp),
      (IHq b assignment rho Hcb (ecs_child_cap M classic HM b code cap Hbc Hcap) HA Ha HFq). reflexivity.
  - destruct (eann_fixed_total M HM (enc_formula p)) as [a Hca].
    pose proof (eann_fixed_unary M classic HM eap_not_pattern (enc_formula p) (enc_formula (Not p))
      a code eq_refl Hca Hcode) as Hg.
    assert (Hac : ~er_order M code a).
    { apply (eas_unary_child_strict M classic HM (EAPFixed (Atom 5)) (EAPCode 0) a code);
        [right; apply EAWCodeHere|exact Hg]. }
    rewrite (ecs_truth_table_not M classic HM cap D stride values truths length a code assignment
      Htruths Hcap Ha (eann_fixed_formula_typed M classic HM p a (eann_qf_language p Hp) Hca) Hg),
      (IH a assignment rho Hca (ecs_child_cap M classic HM a code cap Hac Hcap) HA Ha Hfields). reflexivity.
Qed.

End FixedTruth.

Print Assumptions eann_fixed_qf_truth.
