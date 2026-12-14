(** Completeness for exactly the project's H models, with equality interpreted
    as a setoid relation. All metatheoretic classical reasoning is an explicit
    theorem argument. No conservation theorem is assumed here. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Hilbert Theories HSetoidSemantics
  FOLBridgeSyntax HilbertCompleteness CertifiedProofSearch.
From FOL.Completeness Require Import TarskiCompleteness.
Set Implicit Arguments.
Set Printing Depth 10.
#[local] Existing Instance h_fol_functions.
#[local] Existing Instance h_fol_predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.

Definition hs_of_fol {D : Type}
    (I : @FragmentCore.interp h_fol_functions h_fol_predicates D) (d : D)
    : h_setoid_structure :=
  {| hs_carrier := D;
     hs_equality := fun x y => @FragmentCore.i_atom _ _ D I true (h_vec2 x y);
     hs_membership := fun x y => @FragmentCore.i_atom _ _ D I false (h_vec2 x y);
     hs_hierarchy := fun x => @FragmentCore.i_func _ _ D I tt (h_vec1 x);
     hs_default := d |}.

Theorem hs_encode_term_denote D I d rho t : HTheory.term_wf HTheory.TH t = true ->
  @FragmentCore.eval h_fol_functions h_fol_predicates D I rho (h_encode_term t) =
  hs_term_denote (hs_of_fol I d) rho t.
Proof.
  induction t; cbn; intro H; try discriminate; [reflexivity|].
  destruct n; cbn in H; try discriminate. now rewrite IHt.
Qed.

Theorem hs_encode_denote D I d rho p : HTheory.formula_wf HTheory.TH p = true ->
  (@FragmentCore.sat h_fol_functions h_fol_predicates D I Core.falsity_on
      rho (h_encode p) <-> hs_formula_denote (hs_of_fol I d) rho p).
Proof.
  revert rho. induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intros rho H; cbn in H |- *; try discriminate.
  - apply andb_true_iff in H as [Ht Hu].
    now rewrite (@hs_encode_term_denote D I d rho t Ht),
      (@hs_encode_term_denote D I d rho u Hu).
  - destruct r; cbn in H; try discriminate. apply andb_true_iff in H as [Ht Hu].
    now rewrite (@hs_encode_term_denote D I d rho t Ht),
      (@hs_encode_term_denote D I d rho u Hu).
  - apply andb_true_iff in H as [Hp Hq]. now rewrite IHp, IHq.
  - now rewrite IHp.
  - split; intros Hall x; apply IHp; [exact H|apply Hall|exact H|apply Hall].
Qed.

Fixpoint h_fol_prefix {D : Type} (n : nat) (tau rho : nat -> D) : nat -> D :=
  match n with
  | 0 => rho
  | S n => h_fol_prefix n tau (Core.scons (tau n) rho)
  end.

Lemma h_fol_prefix_ge {D : Type} n (tau rho : nat -> D) k : n <= k ->
  h_fol_prefix n tau rho k = rho (k - n).
Proof.
  revert rho k. induction n; intros rho k H; cbn; [now rewrite Nat.sub_0_r|].
  rewrite IHn by lia. replace (k - n) with (S (k - S n)) by lia. reflexivity.
Qed.

Lemma h_fol_prefix_lt {D : Type} n (tau rho : nat -> D) k : k < n ->
  h_fol_prefix n tau rho k = tau k.
Proof.
  revert rho k. induction n; intros rho k H; [lia|cbn].
  destruct (Nat.lt_ge_cases k n) as [Hlt|Hge].
  - now apply IHn.
  - assert (E : k = n) by lia. subst k. rewrite h_fol_prefix_ge by lia.
    now rewrite Nat.sub_diag.
Qed.

Lemma h_fol_capture_sat D I n (p : h_fol_formula) rho tau :
  @FragmentCore.sat h_fol_functions h_fol_predicates D I Core.falsity_on rho
    (Bounded.capture (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All n p) ->
  @FragmentCore.sat h_fol_functions h_fol_predicates D I Core.falsity_on
    (h_fol_prefix n tau rho) p.
Proof.
  revert rho. induction n; intros rho H; cbn in *; [exact H|].
  apply IHn. apply H.
Qed.

Theorem h_fol_close_sat D I (p : h_fol_formula) rho tau :
  @FragmentCore.sat h_fol_functions h_fol_predicates D I Core.falsity_on rho
    (Bounded.close (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All p) ->
  @FragmentCore.sat h_fol_functions h_fol_predicates D I Core.falsity_on tau p.
Proof.
  unfold Bounded.close. destruct (Bounded.find_bounded p) as [n Hn]; cbn.
  intro H. pose proof (@h_fol_capture_sat D I n p rho tau H) as Hp.
  eapply FragmentFacts.bound_ext; [exact Hn| |exact Hp].
  intros k Hk. symmetry. now apply h_fol_prefix_lt.
Qed.

Lemma h_decode_capture_provable n (p : h_fol_formula) :
  HTheory.Provable HTheory.TH (h_decode p) ->
  HTheory.Provable HTheory.TH (h_decode (Bounded.capture (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All n p)).
Proof. intro H. induction n; cbn; [exact H|now apply D_Gen]. Qed.

Theorem h_decode_close_provable (p : h_fol_formula) :
  HTheory.Provable HTheory.TH (h_decode p) ->
  HTheory.Provable HTheory.TH (h_decode (Bounded.close (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All p)).
Proof. unfold Bounded.close. apply h_decode_capture_provable. Qed.

Definition h_closed_proof_theory (p : h_fol_formula) : Prop :=
  Bounded.closed p /\ HTheory.Provable HTheory.TH (h_decode p).

Theorem h_closed_proof_theory_axiom a p :
  HTheory.axiom_formula HTheory.TH a = Some p ->
  h_closed_proof_theory (Bounded.close (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All (h_encode p)).
Proof.
  intro Ha. split; [apply Bounded.close_closed|].
  apply h_decode_close_provable.
  eapply D_MP; [apply (proj1 (h_decode_encode_equivalent
    (@HTheory.accepted_axiom_language HTheory.TH a p Ha)))|exact (D_Ax a Ha)].
Qed.

Theorem h_closed_proof_theory_model D I rho :
  (forall q, h_closed_proof_theory q ->
    @FragmentCore.sat h_fol_functions h_fol_predicates D I Core.falsity_on rho q) ->
  hs_model (hs_of_fol I (rho 0)).
Proof.
  intros HT a p Ha tau. apply (proj1 (@hs_encode_denote D I (rho 0) tau p
    (@HTheory.accepted_axiom_language HTheory.TH a p Ha))).
  eapply h_fol_close_sat. apply HT. now apply h_closed_proof_theory_axiom with a.
Qed.

Theorem h_model_semantic_completeness
    (classical : forall P : Prop, ~ ~ P -> P) p :
  HTheory.formula_wf HTheory.TH p = true -> HSyntax.closed p = true ->
  (forall M : h_setoid_structure, hs_model M ->
    forall rho, hs_formula_denote M rho p) ->
  HTheory.Provable HTheory.TH p.
Proof.
  intros Hwf Hclosed Hvalid.
  assert (Hdecoded : HTheory.Provable HTheory.TH (h_decode (h_encode p))).
  { eapply (@h_fragment_semantic_completeness classical h_closed_proof_theory (h_encode p)).
    - intros q Hq. exact Hq.
    - now apply h_encode_closed.
    - intros D I rho HT. apply (proj2 (@hs_encode_denote D I (rho 0) rho p Hwf)).
      apply Hvalid. now apply h_closed_proof_theory_model. }
  eapply D_MP; [exact (proj2 (h_decode_encode_equivalent Hwf))|exact Hdecoded].
Qed.

Print Assumptions hs_encode_denote.
Print Assumptions h_fol_close_sat.
Print Assumptions h_closed_proof_theory_model.
Print Assumptions h_model_semantic_completeness.

Theorem h_model_countermodel
    (classical : forall P : Prop, ~ ~ P -> P) p :
  HTheory.formula_wf HTheory.TH p = true -> HSyntax.closed p = true ->
  ~ HTheory.Provable HTheory.TH p ->
  exists M : h_setoid_structure, hs_model M /\
    exists rho, ~ hs_formula_denote M rho p.
Proof.
  intros Hwf Hclosed Hnot. apply classical. intro Hnone. apply Hnot.
  apply (@h_model_semantic_completeness classical p Hwf Hclosed).
  intros M HM rho. apply classical. intro Hfalse. apply Hnone.
  exists M. split; [exact HM|]. now exists rho.
Qed.

Definition h_model_checked_proof
    (classical : forall P : Prop, ~ ~ P -> P) p
    (Hwf : HTheory.formula_wf HTheory.TH p = true)
    (Hclosed : HSyntax.closed p = true)
    (Hvalid : forall M : h_setoid_structure, hs_model M ->
      forall rho, hs_formula_denote M rho p) :
    Checked (HTheory.axiom_formula HTheory.TH) p :=
  @certified_single_proof HTheory.TH p
    (@h_model_semantic_completeness classical p Hwf Hclosed Hvalid).

Theorem h_model_margin_exists
    (classical : forall P : Prop, ~ ~ P -> P) (target : nat -> HSyntax.formula) :
  (forall n, HTheory.formula_wf HTheory.TH (target n) = true /\
    HSyntax.closed (target n) = true) ->
  (exists n, forall M : h_setoid_structure, hs_model M ->
    forall rho, hs_formula_denote M rho (target n)) ->
  exists n, HTheory.Provable HTheory.TH (target n).
Proof.
  intros Hshape [n Hn]. exists n. destruct (Hshape n) as [Hwf Hclosed].
  exact (@h_model_semantic_completeness classical (target n) Hwf Hclosed Hn).
Qed.

Definition h_model_margin_search
    (classical : forall P : Prop, ~ ~ P -> P) (target : nat -> HSyntax.formula)
    (Hshape : forall n, HTheory.formula_wf HTheory.TH (target n) = true /\
      HSyntax.closed (target n) = true)
    (Hexists : exists n, forall M : h_setoid_structure, hs_model M ->
      forall rho, hs_formula_denote M rho (target n)) :
    CheckedFamily HTheory.TH target :=
  @h_margin_proof_search target (@h_model_margin_exists classical target Hshape Hexists).

Print Assumptions h_model_countermodel.
Print Assumptions h_model_checked_proof.
Print Assumptions h_model_margin_exists.
Print Assumptions h_model_margin_search.
