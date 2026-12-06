(** Sound reconstruction of a frozen proof list from its bounded numeric
    diagrams.  Finite lists are recovered by induction, without choice. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  EAProofSyntaxHCorrect EAProofPredicateHilbertSyntax
  EAProofPredicateHilbertPatterns EAProofPredicateHilbertRules
  EAProofPredicateHilbertCorrect EAProofPredicateHilbertArrays.
Import ListNotations.
Unset Implicit Arguments.
Open Scope N_scope.

Lemma eph_prefix_claim_array (d : proof_data axiom_tag) A width i :
  (forall j l, nth_error d j = Some l -> field_at width A j = eph_code (enc_formula (claim l))) ->
  eph_claim_array A width (map claim (firstn i d)).
Proof.
  intros H j p E. rewrite nth_error_map in E.
  destruct (nth_error (firstn i d) j) as [l|] eqn:F; [|discriminate].
  injection E as <-. rewrite nth_error_firstn in F.
  destruct (j <? i)%nat; [exact (H j l F)|discriminate].
Qed.

Lemma eph_prefix_claim_bound cap (d : proof_data axiom_tag) i :
  (forall j l, nth_error d j = Some l -> eph_code (enc_formula (claim l)) <= cap) ->
  eph_claim_bound cap (map claim (firstn i d)).
Proof.
  intros H p Hp. apply In_nth_error in Hp as [j E]. rewrite nth_error_map in E.
  destruct (nth_error (firstn i d) j) as [l|] eqn:F; [|discriminate].
  injection E as <-. rewrite nth_error_firstn in F.
  destruct (j <? i)%nat; [exact (H j l F)|discriminate].
Qed.

Theorem eph_array_values_sound cap root p count L A R :
  eph_array_values cap root (eph_code (enc_formula p)) count L A R ->
  exists d, root = eph_code (enc_proof d) /\ check_proof THFinite d p = true.
Proof.
  intros [Hroot Hcount Hpos HL HA HR Hfirst Hlast Hrows Htarget].
  pose (width := eph_array_width cap).
  fold width in Hfirst, Hlast, Hrows, Htarget.
  destruct (eph_finite_lines count (field_at width A) (field_at width R))
    as [d [Hd Hcodes]].
  { intros i Hi. destruct (Hrows i Hi) as [_ [_ [_ [_ [HF [_ Hrule]]]]]].
    destruct HF as [q [Hq Eq]]. destruct (eph_rule_reason cap A width (N.of_nat i)
      (field_at width A i) (field_at width R i) Hrule) as [why Er].
    exists q,why. auto. }
  assert (Hclaims : forall i l, nth_error d i = Some l ->
    field_at width A i = eph_code (enc_formula (claim l))).
  { intros i l E. exact (proj1 (Hcodes i l E)). }
  assert (Hbounds : forall i l, nth_error d i = Some l ->
    eph_code (enc_formula (claim l)) <= cap).
  { intros i l E. pose proof (proj1 (nth_error_Some d i) ltac:(rewrite E; discriminate)) as Hi.
    rewrite Hd in Hi. destruct (Hrows i Hi) as [_ [_ [Ha _]]].
    now rewrite (Hclaims i l E) in Ha. }
  exists d. split.
  - rewrite <- Hfirst. apply (eph_suffix_reconstruct d (field_at width A)
      (field_at width R) (field_at width L)); [exact Hcodes|now rewrite Hd|].
    intros i Hi. rewrite Hd in Hi. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (Hrows i Hi))))))).
  - apply check_intro.
    + apply eph_check_lines_indexed. intros i l E. cbn [app].
      pose proof (proj1 (nth_error_Some d i) ltac:(rewrite E; discriminate)) as Hi.
      assert (Hlen : length (map claim (firstn i d)) = i).
      { rewrite length_map, length_firstn. lia. }
      assert (Hicap : N.of_nat i <= cap).
      { eapply N.le_trans; [apply (proj2 (eph_of_nat_le i count)); lia|exact Hcount]. }
      destruct l as [q why].
      assert (HpA : eph_claim_array A width (map claim (firstn i d)))
        by (apply eph_prefix_claim_array, Hclaims).
      assert (HpB : eph_claim_bound cap (map claim (firstn i d)))
        by (apply eph_prefix_claim_bound, Hbounds).
      assert (HpL : N.of_nat (length (map claim (firstn i d))) <= cap) by now rewrite Hlen.
      assert (HpR : eph_code (enc_justification why) <= cap).
      { destruct (Hcodes i (Line q why) E) as [_ Er].
        rewrite Hd in Hi. destruct (Hrows i Hi) as [_ [_ [_ [Hr _]]]].
        cbn [reason] in Er. now rewrite Er in Hr. }
      apply (proj1 (eph_rule_values_correct cap A width (map claim (firstn i d)) q why HpA HpB HpL HpR)).
      rewrite Hlen. rewrite Hd in Hi. destruct (Hcodes i (Line q why) E) as [Ec Er].
      destruct (Hrows i Hi) as [_ [_ [_ [_ [_ [_ Hrule]]]]]].
      cbn [claim reason] in Ec, Er. now rewrite Ec, Er in Hrule.
    + assert (Hindex : (count-1 < length d)%nat) by lia.
      destruct (nth_error d (count-1)) as [l|] eqn:E;
        [|exfalso; apply (proj2 (nth_error_Some d (count-1)) Hindex); exact E].
      destruct (Hcodes (count-1)%nat l E) as [Ec Er].
      rewrite Htarget in Ec. apply eph_formula_code_injective in Ec.
      unfold last_claim. rewrite Hd, nth_error_map, E. cbn. now rewrite <- Ec.
Qed.

Theorem eph_proof_values_sound cap root p :
  eph_proof_values cap root (eph_code (enc_formula p)) ->
  exists d, root = eph_code (enc_proof d) /\ check_proof THFinite d p = true.
Proof. intros [count [L [A [R H]]]]. eapply eph_array_values_sound; exact H. Qed.

Print Assumptions eph_array_values_sound.
Print Assumptions eph_proof_values_sound.
