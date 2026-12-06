(** Completeness of the auxiliary proof arrays for the frozen chronological
    Hilbert checker. Array packing changes no packet or line encoding. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  HRelationalProofSoundness EAProofSyntaxV1 EAProofSyntaxHCorrect
  EAProofPredicateHilbertSyntax EAProofPredicateHilbertPatterns
  EAProofPredicateHilbertRules EAProofPredicateHilbertCorrect
  EAProofPredicateHilbertArrays EAProofPredicateHilbertArrayCorrect.
Import ListNotations.
Unset Implicit Arguments.
Open Scope N_scope.

Definition eph_suffix_digits (d : proof_data axiom_tag) :=
  map (fun i => eph_code (enc_proof (skipn i d))) (seq 0 (S (length d))).
Definition eph_claim_digits (d : proof_data axiom_tag) :=
  map (fun l => eph_code (enc_formula (claim l))) d.
Definition eph_reason_digits (d : proof_data axiom_tag) :=
  map (fun l => eph_code (enc_justification (reason l))) d.

Lemma eph_proof_length_code_bound d : N.of_nat (length d) <= eph_code (enc_proof d).
Proof.
  induction d as [|l d IH]; [cbn; lia|]. cbn [length]. rewrite Nat2N.inj_succ.
  pose proof (proj2 (eph_fork_code_bound (enc_line l) (enc_proof d))) as H.
  change (N.succ (N.of_nat (length d)) <= eph_code (Fork (enc_line l) (enc_proof d))). lia.
Qed.

Lemma eph_proof_line_bounds d l : In l d ->
  eph_code (enc_formula (claim l)) <= eph_code (enc_proof d) /\
  eph_code (enc_justification (reason l)) <= eph_code (enc_proof d).
Proof.
  induction d as [|h d IH]; [contradiction|]. intros [<-|Hin].
  - pose proof (proj1 (eph_fork_code_bound (enc_line h) (enc_proof d))) as Hline.
    pose proof (eph_fork_code_bound (enc_formula (claim h)) (enc_justification (reason h))) as Hparts.
    cbn [enc_proof]. unfold enc_line in *. lia.
  - destruct (IH Hin) as [Ha Hr].
    pose proof (proj2 (eph_fork_code_bound (enc_line h) (enc_proof d))) as Htail.
    cbn [enc_proof]. lia.
Qed.

Lemma eph_suffix_code_bound d i : eph_code (enc_proof (skipn i d)) <= eph_code (enc_proof d).
Proof.
  revert i. induction d as [|l d IH]; intros [|i]; cbn [skipn]; try apply N.le_refl.
  pose proof (IH i) as H.
  pose proof (proj2 (eph_fork_code_bound (enc_line l) (enc_proof d))) as Htail.
  cbn [enc_proof]. lia.
Qed.

Lemma eph_skipn_line (d : proof_data axiom_tag) i l :
  nth_error d i = Some l -> skipn i d = l :: skipn (S i) d.
Proof.
  revert i. induction d as [|a d IH]; intros [|i] E; cbn in E; try discriminate.
  - injection E as <-. reflexivity.
  - exact (IH i E).
Qed.

Lemma eph_digits_fit cap digits : Forall (fun d => d <= cap) digits ->
  digits_bounded (field_base (eph_array_width cap)) digits.
Proof.
  intro H. unfold digits_bounded. eapply Forall_impl; [|exact H]. intros d Hd.
  unfold field_base, pow2, eph_array_width. rewrite N2Nat.id.
  change (d <= cap) in Hd. pose proof (eap_pow_exponent_bound (N.succ cap)). lia.
Qed.

Lemma eph_packed_capacity cap digits : Forall (fun d => d <= cap) digits ->
  N.of_nat (length digits) <= N.succ cap ->
  pack_fields (eph_array_width cap) digits <= eph_array_capacity cap.
Proof.
  intros Hd Hl. pose proof (@pack_fields_bound (eph_array_width cap) digits
    (eph_digits_fit cap digits Hd)) as H.
  eapply N.le_trans; [apply N.lt_le_incl; exact H|].
  unfold pow2, eph_array_width, eph_array_capacity. rewrite Nat2N.inj_mul, N2Nat.id.
  apply N.pow_le_mono_r; [lia|]. nia.
Qed.

Lemma eph_packed_map_access {X : Type} cap (f : X -> N) xs i x :
  Forall (fun d => d <= cap) (map f xs) -> nth_error xs i = Some x ->
  field_at (eph_array_width cap) (pack_fields (eph_array_width cap) (map f xs)) i = f x.
Proof.
  intros Hd Hi. rewrite field_at_pack by (apply eph_digits_fit; exact Hd).
  apply nth_error_nth. now rewrite nth_error_map, Hi.
Qed.

Lemma eph_suffix_digits_bounded cap d : eph_code (enc_proof d) <= cap ->
  Forall (fun x => x <= cap) (eph_suffix_digits d).
Proof.
  intro Hcap. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [i [<- _]].
  eapply N.le_trans; [apply eph_suffix_code_bound|exact Hcap].
Qed.
Lemma eph_claim_digits_bounded cap d : eph_code (enc_proof d) <= cap ->
  Forall (fun x => x <= cap) (eph_claim_digits d).
Proof.
  intro Hcap. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [l [<- Hl]].
  eapply N.le_trans; [exact (proj1 (eph_proof_line_bounds d l Hl))|exact Hcap].
Qed.
Lemma eph_reason_digits_bounded cap d : eph_code (enc_proof d) <= cap ->
  Forall (fun x => x <= cap) (eph_reason_digits d).
Proof.
  intro Hcap. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as [l [<- Hl]].
  eapply N.le_trans; [exact (proj2 (eph_proof_line_bounds d l Hl))|exact Hcap].
Qed.

Lemma eph_packed_suffix_access cap d i : eph_code (enc_proof d) <= cap -> (i <= length d)%nat ->
  field_at (eph_array_width cap) (pack_fields (eph_array_width cap) (eph_suffix_digits d)) i =
  eph_code (enc_proof (skipn i d)).
Proof.
  intros Hcap Hi. unfold eph_suffix_digits. rewrite field_at_pack by
    (apply eph_digits_fit; apply eph_suffix_digits_bounded; exact Hcap).
  rewrite (@nth_indep N _ i 0 (eph_code (enc_proof d))) by
    (rewrite length_map, length_seq; lia).
  change (nth i (map (fun j => eph_code (enc_proof (skipn j d))) (seq 0 (S (length d))))
    ((fun j => eph_code (enc_proof (skipn j d))) 0%nat) = eph_code (enc_proof (skipn i d))).
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Theorem eph_proof_values_complete cap d p : eph_code (enc_proof d) <= cap ->
  check_proof THFinite d p = true -> eph_proof_values cap (eph_code (enc_proof d)) (eph_code (enc_formula p)).
Proof.
  intros Hcap Hcheck.
  pose proof (check_valid (axiom_formula THFinite) d p Hcheck) as Hlines.
  assert (Hlast : last_claim d = Some p).
  { unfold check_proof, check in Hcheck. apply andb_true_iff in Hcheck as [_ H].
    destruct (last_claim d) as [q|] eqn:E; [apply formula_eqb_eq in H; now subst q|discriminate]. }
  assert (Hpositive : (0 < length d)%nat).
  { destruct d; [discriminate Hlast|cbn; lia]. }
  assert (Hcount : N.of_nat (length d) <= cap).
  { eapply N.le_trans; [apply eph_proof_length_code_bound|exact Hcap]. }
  pose (L := pack_fields (eph_array_width cap) (eph_suffix_digits d)).
  pose (A := pack_fields (eph_array_width cap) (eph_claim_digits d)).
  pose (R := pack_fields (eph_array_width cap) (eph_reason_digits d)).
  assert (HL : forall i, (i <= length d)%nat ->
    field_at (eph_array_width cap) L i = eph_code (enc_proof (skipn i d))).
  { intros i Hi. exact (eph_packed_suffix_access cap d i Hcap Hi). }
  assert (HA : forall i l, nth_error d i = Some l ->
    field_at (eph_array_width cap) A i = eph_code (enc_formula (claim l))).
  { intros i l E. exact (@eph_packed_map_access (line axiom_tag) cap
      (fun l => eph_code (enc_formula (claim l))) d i l (eph_claim_digits_bounded cap d Hcap) E). }
  assert (HR : forall i l, nth_error d i = Some l ->
    field_at (eph_array_width cap) R i = eph_code (enc_justification (reason l))).
  { intros i l E. exact (@eph_packed_map_access (line axiom_tag) cap
      (fun l => eph_code (enc_justification (reason l))) d i l (eph_reason_digits_bounded cap d Hcap) E). }
  assert (HB : forall i l, nth_error d i = Some l ->
    eph_code (enc_formula (claim l)) <= cap /\ eph_code (enc_justification (reason l)) <= cap).
  { intros i l E. destruct (eph_proof_line_bounds d l (nth_error_In d i E)) as [Hc Hr]. lia. }
  assert (HT : forall i l, nth_error d i = Some l -> formula_wf TH (claim l) = true).
  { intros i l E. rewrite <- hr_hfinite_formula_language. apply provable_language.
    eapply forall_nth_error.
    - exact (@check_lines_sound axiom_tag (axiom_formula THFinite) [] d (Forall_nil _) Hlines).
    - now rewrite nth_error_map, E. }
  exists (length d),L,A,R. constructor.
  - exact Hcap.
  - exact Hcount.
  - exact Hpositive.
  - apply eph_packed_capacity; [now apply eph_suffix_digits_bounded|].
    unfold eph_suffix_digits. rewrite length_map, length_seq, Nat2N.inj_succ. lia.
  - apply eph_packed_capacity; [now apply eph_claim_digits_bounded|].
    unfold eph_claim_digits. rewrite length_map. lia.
  - apply eph_packed_capacity; [now apply eph_reason_digits_bounded|].
    unfold eph_reason_digits. rewrite length_map. lia.
  - rewrite HL by lia. reflexivity.
  - rewrite HL by lia. now rewrite skipn_all.
  - intros i Hi. destruct (nth_error d i) as [[q why]|] eqn:E;
      [|exfalso; apply (proj2 (nth_error_Some d i) Hi); exact E].
    destruct (HB i (Line q why) E) as [Hclaim Hreason].
    cbn [claim reason] in Hclaim, Hreason.
    unfold eph_row_values. rewrite !HL by lia. rewrite (HA i (Line q why) E), (HR i (Line q why) E).
    cbn [claim reason]. split; [eapply N.le_trans; [apply eph_suffix_code_bound|exact Hcap]|].
    split; [eapply N.le_trans; [apply eph_suffix_code_bound|exact Hcap]|].
    split; [exact Hclaim|]. split; [exact Hreason|]. split.
    + exists q. split; [exact (HT i (Line q why) E)|reflexivity].
    + split.
      * apply eph_cons_relation_correct. now rewrite (eph_skipn_line d i (Line q why) E).
      * assert (Hlen : length (map claim (firstn i d)) = i).
        { rewrite length_map, length_firstn. lia. }
        pose proof (proj1 (eph_check_lines_indexed (axiom_formula THFinite) [] d) Hlines i (Line q why) E)
          as Hline. cbn [app] in Hline.
        pose proof (proj2 (eph_rule_values_correct cap A (eph_array_width cap)
          (map claim (firstn i d)) q why
          (eph_prefix_claim_array d A (eph_array_width cap) i HA)
          (eph_prefix_claim_bound cap d i ltac:(intros j l Ej; exact (proj1 (HB j l Ej))))
          ltac:(rewrite Hlen; eapply N.le_trans; [apply (proj2 (eph_of_nat_le i (length d))); lia|exact Hcount])
          Hreason) Hline) as Hrule. now rewrite Hlen in Hrule.
  - unfold last_claim in Hlast. rewrite nth_error_map in Hlast.
    destruct (nth_error d (length d-1)) as [l|] eqn:E; [|discriminate].
    cbn in Hlast. injection Hlast as Hlp. now rewrite (HA _ l E), Hlp.
Qed.

Print Assumptions eph_proof_values_complete.
