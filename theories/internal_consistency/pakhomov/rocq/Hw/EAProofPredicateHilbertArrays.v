(** Numeric proof-array invariants.  The arrays are auxiliary witnesses for the
    unchanged version-one list encoding; claims may have free variables. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  EAProofSyntaxHCorrect EAProofPredicateHilbertSyntax
  EAProofPredicateHilbertPatterns EAProofPredicateHilbertRules
  EAProofPredicateHilbertCorrect.
Import ListNotations.
Unset Implicit Arguments.
Open Scope N_scope.

Definition eph_array_width cap := N.to_nat (N.succ cap).
Definition eph_array_capacity cap := 2 ^ (N.succ cap * N.succ cap).
Definition eph_row_values cap L A R width i :=
  field_at width L i <= cap /\ field_at width L (S i) <= cap /\
  field_at width A i <= cap /\ field_at width R i <= cap /\
  eap_h_formula_valid (field_at width A i) /\
  eph_cons_relation (field_at width A i) (field_at width R i)
    (field_at width L (S i)) (field_at width L i) /\
  eph_rule_values cap A width (N.of_nat i) (field_at width A i) (field_at width R i).

Record eph_array_values cap root target count L A R : Prop := {
  eph_root_bound : root <= cap;
  eph_count_bound : N.of_nat count <= cap;
  eph_count_positive : (0 < count)%nat;
  eph_suffix_array_bound : L <= eph_array_capacity cap;
  eph_claim_array_bound : A <= eph_array_capacity cap;
  eph_reason_array_bound : R <= eph_array_capacity cap;
  eph_suffix_first : field_at (eph_array_width cap) L 0 = root;
  eph_suffix_last : field_at (eph_array_width cap) L count = eph_code (Atom 0);
  eph_rows_valid : forall i, (i < count)%nat ->
    eph_row_values cap L A R (eph_array_width cap) i;
  eph_target_last : field_at (eph_array_width cap) A (count-1) = target
}.
Definition eph_proof_values cap root target :=
  exists count L A R, eph_array_values cap root target count L A R.

Lemma eph_rule_reason cap A width i c r : eph_rule_values cap A width i c r ->
  exists why, r = eph_code (enc_justification why).
Proof.
  intros [[a [Ha [[tag [p [Ea [Ep Hax]]]] Hr]]]|[Hmp|Hgen]].
  - subst a. apply eph_ax_relation_correct in Hr. eauto.
  - destruct Hmp as [j [k [a [b [Hj [Hk [Ha [Hb [Hji [Hki [Ea [Eb [Er Himp]]]]]]]]]]]]]. eauto.
  - destruct Hgen as [j [a [Hj [Ha [Hji [Ea [Er Hall]]]]]]]. eauto.
Qed.

Lemma eph_finite_lines count (a r : nat -> N) :
  (forall i, (i < count)%nat -> exists p why,
    a i = eph_code (enc_formula p) /\ r i = eph_code (enc_justification why)) ->
  exists d : proof_data axiom_tag, length d = count /\
    forall i l, nth_error d i = Some l ->
      a i = eph_code (enc_formula (claim l)) /\ r i = eph_code (enc_justification (reason l)).
Proof.
  revert a r. induction count as [|count IH]; intros a r H.
  - exists []. split; [reflexivity|]. intros [|i] l E; discriminate.
  - destruct (H 0%nat ltac:(lia)) as [p [why [Ha Hr]]].
    destruct (IH (fun i => a (S i)) (fun i => r (S i))) as [d [Hd Hdr]].
    { intros i Hi. apply H. lia. }
    exists (Line p why :: d). split; [cbn; now rewrite Hd|].
    intros [|i] l E; cbn in E.
    + injection E as <-. exact (conj Ha Hr).
    + exact (Hdr i l E).
Qed.

Lemma eph_suffix_reconstruct d (a r L : nat -> N) :
  (forall i l, nth_error d i = Some l ->
    a i = eph_code (enc_formula (claim l)) /\ r i = eph_code (enc_justification (reason l))) ->
  L (length d) = eph_code (Atom 0) ->
  (forall i, (i < length d)%nat -> eph_cons_relation (a i) (r i) (L (S i)) (L i)) ->
  L 0%nat = eph_code (enc_proof d).
Proof.
  revert a r L. induction d as [|[p why] d IH]; intros a r L Hrows Hlast Hcons.
  - exact Hlast.
  - assert (Htail : L 1%nat = eph_code (enc_proof d)).
    { apply (IH (fun i => a (S i)) (fun i => r (S i)) (fun i => L (S i))).
      - intros i l E. apply (Hrows (S i) l E).
      - exact Hlast.
      - intros i Hi. apply Hcons. cbn. lia. }
    destruct (Hrows 0%nat (Line p why) eq_refl) as [Ha Hr].
    specialize (Hcons 0%nat ltac:(cbn; lia)). cbn [claim reason] in Ha, Hr.
    rewrite Ha, Hr, Htail, eph_cons_relation_correct in Hcons. exact Hcons.
Qed.

Lemma eph_check_lines_indexed {tag : Type} (af : tag -> option formula) previous d :
  check_lines af previous d = true <->
  forall i l, nth_error d i = Some l ->
    check_line af (previous ++ map claim (firstn i d)) l = true.
Proof.
  revert previous. induction d as [|l d IH]; intro previous; cbn [check_lines].
  - split; [intros H [|i] x E; discriminate|reflexivity].
  - rewrite andb_true_iff, IH. split.
    + intros [Hl Hd] [|i] x E; cbn [nth_error] in E.
      * injection E as <-. cbn. now rewrite app_nil_r.
      * change (check_line af (previous ++ ([claim l] ++ map claim (firstn i d))) x = true).
        rewrite app_assoc. exact (Hd i x E).
    + intro H. split.
      * specialize (H 0%nat l eq_refl). cbn in H. now rewrite app_nil_r in H.
      * intros i x E. specialize (H (S i) x E). cbn [firstn map] in H.
        now rewrite <- app_assoc.
Qed.

Print Assumptions eph_finite_lines.
Print Assumptions eph_suffix_reconstruct.
Print Assumptions eph_check_lines_indexed.
