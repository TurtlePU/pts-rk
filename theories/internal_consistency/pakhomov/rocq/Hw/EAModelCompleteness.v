(** Completeness for the original EA calculus and native relational models.
    The classical metatheoretic parameter is explicit. This theorem supplies
    object provability, not a practical certificate-construction bound. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Hilbert Theories EARelationalSemantics
  EAFOLBridgeSyntax EAHilbertCompleteness EAFOLModel CertifiedProofSearch.
From FOL.Completeness Require Import TarskiCompleteness.
Set Implicit Arguments.
#[local] Existing Instance ea_fol_functions.
#[local] Existing Instance ea_fol_predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.

Fixpoint ea_fol_prefix {D : Type} (n : nat) (tau rho : nat -> D) : nat -> D :=
  match n with
  | 0 => rho
  | S n => ea_fol_prefix n tau (Core.scons (tau n) rho)
  end.

Lemma ea_fol_prefix_ge {D : Type} n (tau rho : nat -> D) k : n <= k ->
  ea_fol_prefix n tau rho k = rho (k - n).
Proof.
  revert rho k. induction n; intros rho k H; cbn; [now rewrite Nat.sub_0_r|].
  rewrite IHn by lia. replace (k - n) with (S (k - S n)) by lia. reflexivity.
Qed.

Lemma ea_fol_prefix_lt {D : Type} n (tau rho : nat -> D) k : k < n ->
  ea_fol_prefix n tau rho k = tau k.
Proof.
  revert rho k. induction n; intros rho k H; [lia|cbn].
  destruct (Nat.lt_ge_cases k n) as [Hlt|Hge].
  - now apply IHn.
  - assert (E : k = n) by lia. subst k. rewrite ea_fol_prefix_ge by lia.
    now rewrite Nat.sub_diag.
Qed.

Lemma ea_fol_capture_sat D I n (p : ea_fol_formula) rho tau :
  @FragmentCore.sat ea_fol_functions ea_fol_predicates D I Core.falsity_on rho
    (Bounded.capture (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All n p) ->
  @FragmentCore.sat ea_fol_functions ea_fol_predicates D I Core.falsity_on
    (ea_fol_prefix n tau rho) p.
Proof.
  revert rho. induction n; intros rho H; cbn in *; [exact H|].
  apply IHn. apply H.
Qed.

Theorem ea_fol_close_sat D I (p : ea_fol_formula) rho tau :
  @FragmentCore.sat ea_fol_functions ea_fol_predicates D I Core.falsity_on rho
    (Bounded.close (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All p) ->
  @FragmentCore.sat ea_fol_functions ea_fol_predicates D I Core.falsity_on tau p.
Proof.
  unfold Bounded.close. destruct (Bounded.find_bounded p) as [n Hn]; cbn.
  intro H. pose proof (@ea_fol_capture_sat D I n p rho tau H) as Hp.
  eapply FragmentFacts.bound_ext; [exact Hn| |exact Hp].
  intros k Hk. symmetry. now apply ea_fol_prefix_lt.
Qed.

Lemma ea_decode_capture_provable n (p : ea_fol_formula) :
  EATheory.Provable EATheory.TEA (ea_decode p) ->
  EATheory.Provable EATheory.TEA (ea_decode (Bounded.capture (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All n p)).
Proof. intro H. induction n; cbn; [exact H|now apply D_Gen]. Qed.

Theorem ea_decode_close_provable (p : ea_fol_formula) :
  EATheory.Provable EATheory.TEA (ea_decode p) ->
  EATheory.Provable EATheory.TEA (ea_decode (Bounded.close (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All p)).
Proof. unfold Bounded.close. apply ea_decode_capture_provable. Qed.

Definition ea_closed_proof_theory (p : ea_fol_formula) : Prop :=
  Bounded.closed p /\ EATheory.Provable EATheory.TEA (ea_decode p).

Theorem ea_closed_proof_theory_axiom a p :
  EATheory.axiom_formula EATheory.TEA a = Some p ->
  ea_closed_proof_theory (Bounded.close (ops := Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All (ea_encode p)).
Proof.
  intro Ha. split; [apply Bounded.close_closed|].
  apply ea_decode_close_provable.
  eapply D_MP; [apply (proj1 (ea_decode_encode_equivalent
    (@EATheory.accepted_axiom_language EATheory.TEA a p Ha)))|exact (D_Ax a Ha)].
Qed.

Theorem ea_closed_proof_theory_axioms D I rho :
  (forall q, ea_closed_proof_theory q ->
    @FragmentCore.sat ea_fol_functions ea_fol_predicates D I Core.falsity_on rho q) ->
  eaf_axioms I.
Proof.
  intros HT a p Ha tau. eapply ea_fol_close_sat. apply HT.
  now apply ea_closed_proof_theory_axiom with a.
Qed.

Theorem ea_model_semantic_completeness
    (classic : forall P : Prop, ~~ P -> P) p :
  formula_wf TEA p = true -> closed p = true ->
  (forall M : ea_rel_structure, er_model M -> forall rho, er_formula_denote M rho p) ->
  Provable TEA p.
Proof.
  intros Hwf Hclosed Hvalid.
  assert (Hd : Provable TEA (ea_decode (ea_encode p))).
  { eapply (@ea_fragment_semantic_completeness classic ea_closed_proof_theory (ea_encode p)).
    - intros q Hq. exact Hq.
    - now apply ea_encode_closed.
    - intros D I rho HT.
      pose proof (@ea_closed_proof_theory_axioms D I rho HT) as HA.
      apply (proj2 (@eaf_encode_denote D I classic HA (rho 0) rho p Hwf)).
      apply Hvalid. now apply eaf_model. }
  eapply D_MP; [exact (proj2 (ea_decode_encode_equivalent Hwf))|exact Hd].
Qed.

Definition ea_model_checked_proof
    (classic : forall P : Prop, ~~ P -> P) p
    (Hwf : formula_wf TEA p = true) (Hclosed : closed p = true)
    (Hvalid : forall M : ea_rel_structure, er_model M -> forall rho, er_formula_denote M rho p) :
    Checked (axiom_formula TEA) p :=
  @certified_single_proof TEA p
    (@ea_model_semantic_completeness classic p Hwf Hclosed Hvalid).

Print Assumptions ea_closed_proof_theory_axioms.
Print Assumptions ea_model_semantic_completeness.
Print Assumptions ea_model_checked_proof.
