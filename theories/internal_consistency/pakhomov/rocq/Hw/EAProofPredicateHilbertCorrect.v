(** Exact local correspondence with the original chronological Hilbert rules.
    Previous claims and the current claim are typed formulas; no closedness
    hypothesis is made. *)
From Stdlib Require Import Arith.PeanoNat Lists.List NArith.NArith Lia Bool.Bool.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticSemantics EAProofSyntaxTree EAProofPredicateHilbertSyntax
  EAProofPredicateHilbertPatterns EAProofPredicateHilbertRules.
Import ListNotations.
Unset Implicit Arguments.
Open Scope N_scope.

Lemma eph_of_nat_le i j : N.of_nat i <= N.of_nat j <-> (i <= j)%nat.
Proof. rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff, !Nat2N.id. reflexivity. Qed.
Lemma eph_strict_reference i n : N.succ i <= N.of_nat n <-> (N.to_nat i < n)%nat.
Proof. rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff,
  N2Nat.inj_succ, Nat2N.id. lia. Qed.

Definition eph_claim_array A width previous := forall i p,
  nth_error previous i = Some p -> field_at width A i = eph_code (enc_formula p).
Definition eph_claim_bound cap previous := forall p, In p previous -> eph_code (enc_formula p) <= cap.

Theorem eph_mp_values_correct cap A width previous p why :
  eph_claim_array A width previous -> eph_claim_bound cap previous ->
  N.of_nat (length previous) <= cap ->
  (eph_mp_values cap A width (N.of_nat (length previous))
      (eph_code (enc_formula p)) (eph_code (enc_justification why)) <->
    exists i j q, why = MP i j /\ nth_error previous i = Some (Imp q p) /\
      nth_error previous j = Some q).
Proof.
  intros Harray Hbound Hlen. split.
  - intros [i [j [ai [aj [Hi [Hj [Hai [Haj [Hin [Hjn [Ei [Ej [Er Himp]]]]]]]]]]]]].
    apply eph_strict_reference in Hin. apply eph_strict_reference in Hjn.
    destruct (nth_error previous (N.to_nat i)) as [f|] eqn:Fi;
      [|exfalso; apply (proj2 (nth_error_Some previous (N.to_nat i)) Hin); exact Fi].
    destruct (nth_error previous (N.to_nat j)) as [q|] eqn:Fj;
      [|exfalso; apply (proj2 (nth_error_Some previous (N.to_nat j)) Hjn); exact Fj].
    rewrite (Harray _ _ Fi) in Ei. rewrite (Harray _ _ Fj) in Ej.
    rewrite Ei, Ej, eph_imp_relation_correct in Himp.
    apply eph_formula_code_injective in Himp. subst f.
    apply eph_reason_code_injective in Er.
    exists (N.to_nat i), (N.to_nat j), q. auto.
  - intros [i [j [q [-> [Fi Fj]]]]].
    pose proof (proj1 (nth_error_Some previous i) ltac:(rewrite Fi; discriminate)) as Hin.
    pose proof (proj1 (nth_error_Some previous j) ltac:(rewrite Fj; discriminate)) as Hjn.
    exists (N.of_nat i), (N.of_nat j), (eph_code (enc_formula (Imp q p))), (eph_code (enc_formula q)).
    split; [eapply N.le_trans; [apply (proj2 (eph_of_nat_le i (length previous))); lia|exact Hlen]|].
    split; [eapply N.le_trans; [apply (proj2 (eph_of_nat_le j (length previous))); lia|exact Hlen]|].
    split; [apply Hbound; eapply nth_error_In; exact Fi|].
    split; [apply Hbound; eapply nth_error_In; exact Fj|].
    split; [apply eph_strict_reference; now rewrite Nat2N.id|].
    split; [apply eph_strict_reference; now rewrite Nat2N.id|].
    rewrite !Nat2N.id. split; [symmetry; apply Harray, Fi|].
    split; [symmetry; apply Harray, Fj|]. split; [reflexivity|].
    apply eph_imp_relation_correct. reflexivity.
Qed.

Theorem eph_gen_values_correct cap A width previous p why :
  eph_claim_array A width previous -> eph_claim_bound cap previous ->
  N.of_nat (length previous) <= cap ->
  (eph_gen_values cap A width (N.of_nat (length previous))
      (eph_code (enc_formula p)) (eph_code (enc_justification why)) <->
    exists i q, why = Gen i /\ nth_error previous i = Some q /\ p = All q).
Proof.
  intros Harray Hbound Hlen. split.
  - intros [i [ai [Hi [Hai [Hin [Ei [Er Hall]]]]]]].
    apply eph_strict_reference in Hin.
    destruct (nth_error previous (N.to_nat i)) as [q|] eqn:Fi;
      [|exfalso; apply (proj2 (nth_error_Some previous (N.to_nat i)) Hin); exact Fi].
    rewrite (Harray _ _ Fi) in Ei. rewrite Ei, eph_all_relation_correct in Hall.
    apply eph_formula_code_injective in Hall. apply eph_reason_code_injective in Er.
    exists (N.to_nat i),q. auto.
  - intros [i [q [-> [Fi ->]]]].
    pose proof (proj1 (nth_error_Some previous i) ltac:(rewrite Fi; discriminate)) as Hin.
    exists (N.of_nat i), (eph_code (enc_formula q)).
    split; [eapply N.le_trans; [apply (proj2 (eph_of_nat_le i (length previous))); lia|exact Hlen]|].
    split; [apply Hbound; eapply nth_error_In; exact Fi|].
    split; [apply eph_strict_reference; now rewrite Nat2N.id|].
    rewrite Nat2N.id. split; [symmetry; apply Harray, Fi|]. split; [reflexivity|].
    apply eph_all_relation_correct. reflexivity.
Qed.

Definition eph_axiom_relation a c := exists tag p,
  a = eph_code (enc_axiom tag) /\ c = eph_code (enc_formula p) /\
  axiom_formula THFinite tag = Some p.
Definition eph_ax_values cap claim reason := exists a,
  a <= cap /\ eph_axiom_relation a claim /\ eph_ax_relation a reason.
Definition eph_rule_values cap A width n claim reason :=
  eph_ax_values cap claim reason \/ eph_mp_values cap A width n claim reason \/
    eph_gen_values cap A width n claim reason.

Lemma eph_fork_code_bound a b : eph_code a < eph_code (Fork a b) /\ eph_code b < eph_code (Fork a b).
Proof. apply eap_fork_arithmetic_decreases, eap_fork_arithmetic_trees. reflexivity. Qed.

Theorem eph_ax_values_correct cap p why : eph_code (enc_justification why) <= cap ->
  (eph_ax_values cap (eph_code (enc_formula p)) (eph_code (enc_justification why)) <->
    exists tag, why = Ax tag /\ axiom_formula THFinite tag = Some p).
Proof.
  intro Hcap. split.
  - intros [a [Ha [[tag [q [Ea [Eq Hax]]]] Er]]].
    apply eph_formula_code_injective in Eq. subst q a.
    apply eph_ax_relation_correct in Er. apply eph_reason_code_injective in Er.
    exists tag. auto.
  - intros [tag [-> Hax]]. exists (eph_code (enc_axiom tag)). split.
    + pose proof (eph_fork_code_bound (Atom 0) (enc_axiom tag)) as [_ H].
      change (eph_code (Fork (Atom 0) (enc_axiom tag)) <= cap) in Hcap. lia.
    + split; [exists tag,p; auto|]. apply eph_ax_relation_correct. reflexivity.
Qed.

Theorem eph_check_line_cases previous p why :
  check_line (axiom_formula THFinite) previous (Line p why) = true <->
  (exists tag, why = Ax tag /\ axiom_formula THFinite tag = Some p) \/
  (exists i j q, why = MP i j /\ nth_error previous i = Some (Imp q p) /\ nth_error previous j = Some q) \/
  (exists i q, why = Gen i /\ nth_error previous i = Some q /\ p = All q).
Proof.
  destruct why as [tag|i j|i]; cbn [check_line reason claim].
  - destruct (axiom_formula THFinite tag) as [q|] eqn:E.
    + rewrite formula_eqb_eq. split; [intro H; subst; left; exists tag; auto|].
      intros [[tag' [H Hax]]|[[a [b [r [H _]]]]|[a [r [H _]]]]]; try discriminate.
      inversion H; subst tag'. rewrite E in Hax. now injection Hax.
    + split; [discriminate|]. intros [[tag' [H Hax]]|[[a [b [r [H _]]]]|[a [r [H _]]]]];
        try discriminate. inversion H; subst tag'. congruence.
  - split.
    + destruct (nth_error previous i) as [f|] eqn:Fi; [|discriminate].
      destruct f; try discriminate. destruct (nth_error previous j) as [q|] eqn:Fj; [|discriminate].
      rewrite andb_true_iff, !formula_eqb_eq. intros [-> ->]. right; left. exists i,j,q. auto.
    + intros [[tag [H _]]|[[a [b [q [H [Fi Fj]]]]]|[a [q [H _]]]]]; try discriminate.
      inversion H; subst a b. rewrite Fi, Fj, !formula_eqb_refl. reflexivity.
  - split.
    + destruct (nth_error previous i) as [q|] eqn:Fi; [|discriminate].
      rewrite formula_eqb_eq. intro H. right; right. exists i,q. auto.
    + intros [[tag [H _]]|[[a [b [q [H _]]]]|[a [q [H [Fi ->]]]]]]; try discriminate.
      inversion H; subst a. now rewrite Fi, formula_eqb_refl.
Qed.

Theorem eph_rule_values_correct cap A width previous p why :
  eph_claim_array A width previous -> eph_claim_bound cap previous ->
  N.of_nat (length previous) <= cap -> eph_code (enc_justification why) <= cap ->
  (eph_rule_values cap A width (N.of_nat (length previous))
      (eph_code (enc_formula p)) (eph_code (enc_justification why)) <->
    check_line (axiom_formula THFinite) previous (Line p why) = true).
Proof.
  intros HA HB HL HR. unfold eph_rule_values.
  rewrite (eph_ax_values_correct cap p why HR),
    (eph_mp_values_correct cap A width previous p why HA HB HL),
    (eph_gen_values_correct cap A width previous p why HA HB HL), eph_check_line_cases.
  reflexivity.
Qed.

Print Assumptions eph_mp_values_correct.
Print Assumptions eph_gen_values_correct.
Print Assumptions eph_ax_values_correct.
Print Assumptions eph_rule_values_correct.
