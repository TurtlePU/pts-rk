(** Exhaustive search for checked certificates in the frozen numerical format.

    Every finite stage examines a square of (margin, numerical packet code)
    pairs. The decoder and checker are those of [ProofCode]; neither the
    wire format nor the object theories are changed. A proved existence in
    Prop is converted to an executable result in Type by constructive
    decidable search over nat. No conservation principle is assumed here.
    The final adapter takes such a principle as an explicit theorem argument.

    This is a reference computability construction. Numerical enumeration
    reaches even short proof packets only at very large bounds; no practical
    complexity claim is made. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith
  Lia Logic.ConstructiveEpsilon.
From Hw Require Import Syntax Hilbert Theories ProofCode.
Import ListNotations.
Set Implicit Arguments.

(** The finite numerical square has exactly [bound * bound] entries. *)
Definition proof_search_codes (bound : nat) : list (nat * N) :=
  flat_map (fun n => map (fun k => (n, N.of_nat k)) (seq 0 bound))
    (seq 0 bound).

Theorem proof_search_codes_spec bound n c :
  In (n,c) (proof_search_codes bound) <->
  n < bound /\ N.to_nat c < bound.
Proof.
  unfold proof_search_codes. rewrite in_flat_map. split.
  - intros [m [Hm Hc]]. apply in_map_iff in Hc as [k [E Hk]].
    inversion E; subst. apply in_seq in Hm. apply in_seq in Hk.
    rewrite Nat2N.id. lia.
  - intros [Hn Hc]. exists n. split; [apply in_seq; lia|].
    apply in_map_iff. exists (N.to_nat c). split.
    + now rewrite N2Nat.id.
    + apply in_seq. lia.
Qed.

Lemma flat_map_fixed_length {A B : Type} (f : A -> list B) xs k :
  (forall x, In x xs -> length (f x) = k) ->
  length (flat_map f xs) = length xs * k.
Proof.
  induction xs as [|x xs IH]; intro H; cbn; [reflexivity|].
  rewrite length_app, H by now left. rewrite IH.
  - reflexivity.
  - intros y Hy. apply H. now right.
Qed.

Theorem proof_search_codes_length bound :
  length (proof_search_codes bound) = bound * bound.
Proof.
  unfold proof_search_codes. rewrite flat_map_fixed_length with (k := bound).
  - now rewrite length_seq.
  - intros. now rewrite length_map, length_seq.
Qed.

(** Filtering optional values is separate from the particular proof checker. *)
Fixpoint search_collect {A B : Type} (f : A -> option B) (xs : list A) : list B :=
  match xs with
  | [] => []
  | x :: rest =>
      match f x with
      | Some y => y :: search_collect f rest
      | None => search_collect f rest
      end
  end.

Theorem search_collect_spec {A B : Type} (f : A -> option B) xs y :
  In y (search_collect f xs) <-> exists x, In x xs /\ f x = Some y.
Proof.
  induction xs as [|x xs IH]; cbn.
  - split; [contradiction|intros [z [H _]]; contradiction].
  - destruct (f x) as [v|] eqn:E; cbn; rewrite IH.
    + split.
      * intros [H|[z [Hz Hf]]].
        -- subst. exists x. auto.
        -- exists z. auto.
      * intros [z [[H|Hz] Hf]].
        -- subst z. rewrite E in Hf. inversion Hf. now left.
        -- right. exists z. auto.
    + split.
      * intros [z [Hz Hf]]. exists z. auto.
      * intros [z [[H|Hz] Hf]].
        -- subst z. congruence.
        -- exists z. auto.
Qed.

Theorem search_collect_length {A B : Type} (f : A -> option B) xs :
  length (search_collect f xs) <= length xs.
Proof. induction xs; cbn; [lia|destruct (f a); cbn; lia]. Qed.

Fixpoint search_first {A B : Type} (f : A -> option B) (xs : list A) : option B :=
  match xs with
  | [] => None
  | x :: rest => match f x with Some y => Some y | None => search_first f rest end
  end.

Theorem search_first_collect {A B : Type} (f : A -> option B) xs :
  search_first f xs = hd_error (search_collect f xs).
Proof. induction xs; cbn; [reflexivity|destruct (f a); cbn; auto]. Qed.

Theorem search_first_sound {A B : Type} (f : A -> option B) xs y :
  search_first f xs = Some y -> In y (search_collect f xs).
Proof.
  rewrite search_first_collect. destruct (search_collect f xs); cbn;
    [discriminate|intro H; inversion H; now left].
Qed.

Theorem search_first_complete {A B : Type} (f : A -> option B) xs y :
  In y (search_collect f xs) -> exists z, search_first f xs = Some z.
Proof.
  rewrite search_first_collect. destruct (search_collect f xs); cbn;
    [contradiction|intros; eauto].
Qed.

Theorem search_first_none {A B : Type} (f : A -> option B) xs :
  search_first f xs = None <-> forall y, ~ In y (search_collect f xs).
Proof.
  rewrite search_first_collect. destruct (search_collect f xs); cbn.
  - split; auto.
  - split; [discriminate|intro H; exfalso; apply (H b); now left].
Qed.

Record proof_search_entry : Type := SearchEntry {
  entry_margin : nat;
  entry_code : N;
  entry_certificate : proof_data axiom_tag
}.

Definition proof_search_entry_valid (T : theory) (target : nat -> formula)
    (entry : proof_search_entry) : Prop :=
  check_proof T (entry_certificate entry) (target (entry_margin entry)) = true /\
  entry_code entry = encode_packet_code
    (Packet T (target (entry_margin entry)) (entry_certificate entry)).

Definition proof_search_decode (T : theory) (target : nat -> formula)
    (nc : nat * N) : option proof_search_entry :=
  match validated_decode T (target (fst nc)) (snd nc) with
  | Some cert => Some (SearchEntry (fst nc) (snd nc) cert)
  | None => None
  end.

Theorem proof_search_validated_exact T phi c cert :
  validated_decode T phi c = Some cert <->
  check_proof T cert phi = true /\ c = encode_packet_code (Packet T phi cert).
Proof.
  split; [apply validated_decode_sound|].
  intros [H E]. subst c. now apply validated_decode_roundtrip.
Qed.

Theorem proof_search_decode_spec T target nc entry :
  proof_search_decode T target nc = Some entry <->
  nc = (entry_margin entry, entry_code entry) /\
  proof_search_entry_valid T target entry.
Proof.
  destruct nc as [n c]. destruct entry as [m k cert].
  unfold proof_search_decode, proof_search_entry_valid; cbn. split.
  - destruct (validated_decode T (target n) c) as [d|] eqn:E; [|discriminate].
    intro H; inversion H; subst. split; [reflexivity|].
    now apply validated_decode_sound in E.
  - intros [E H]. inversion E; subst. apply proof_search_validated_exact in H.
    now rewrite H.
Qed.

Definition enumerate_certificates T target bound : list proof_search_entry :=
  search_collect (proof_search_decode T target) (proof_search_codes bound).

Theorem enumerate_certificates_spec T target bound entry :
  In entry (enumerate_certificates T target bound) <->
  entry_margin entry < bound /\ N.to_nat (entry_code entry) < bound /\
  proof_search_entry_valid T target entry.
Proof.
  unfold enumerate_certificates. rewrite search_collect_spec. split.
  - intros [nc [Hnc H]]. apply proof_search_decode_spec in H as [E H].
    subst nc. apply proof_search_codes_spec in Hnc. tauto.
  - intros [Hn [Hc H]]. exists (entry_margin entry, entry_code entry). split.
    + apply proof_search_codes_spec. auto.
    + apply proof_search_decode_spec. auto.
Qed.

Theorem enumerate_certificates_length T target bound :
  length (enumerate_certificates T target bound) <= bound * bound.
Proof.
  unfold enumerate_certificates.
  eapply Nat.le_trans; [apply search_collect_length|].
  rewrite proof_search_codes_length. reflexivity.
Qed.

Theorem enumerate_certificates_complete T target n cert :
  check_proof T cert (target n) = true ->
  In (SearchEntry n (encode_packet_code (Packet T (target n) cert)) cert)
    (enumerate_certificates T target
      (S (Nat.max n (N.to_nat (encode_packet_code (Packet T (target n) cert)))))).
Proof.
  intro H. apply enumerate_certificates_spec. cbn.
  split; [lia|]. split; [lia|]. split; [exact H|reflexivity].
Qed.

Theorem enumerate_certificates_monotone T target a b entry :
  a <= b -> In entry (enumerate_certificates T target a) ->
  In entry (enumerate_certificates T target b).
Proof. rewrite !enumerate_certificates_spec. intros. intuition lia. Qed.

Definition bounded_proof_search T target bound : option proof_search_entry :=
  search_first (proof_search_decode T target) (proof_search_codes bound).

Theorem bounded_proof_search_sound T target bound entry :
  bounded_proof_search T target bound = Some entry ->
  entry_margin entry < bound /\ N.to_nat (entry_code entry) < bound /\
  proof_search_entry_valid T target entry.
Proof.
  intro H. apply enumerate_certificates_spec. now apply search_first_sound.
Qed.

Theorem bounded_proof_search_complete T target bound entry :
  In entry (enumerate_certificates T target bound) ->
  exists found, bounded_proof_search T target bound = Some found.
Proof. apply search_first_complete. Qed.

Theorem bounded_proof_search_none T target bound :
  bounded_proof_search T target bound = None <->
  forall n cert, n < bound ->
    N.to_nat (encode_packet_code (Packet T (target n) cert)) < bound ->
    check_proof T cert (target n) <> true.
Proof.
  unfold bounded_proof_search. rewrite search_first_none. split.
  - intros H n cert Hn Hc Hcheck.
    apply (H (SearchEntry n (encode_packet_code (Packet T (target n) cert)) cert)).
    apply enumerate_certificates_spec. cbn.
    split; [exact Hn|]. split; [exact Hc|]. split; [exact Hcheck|reflexivity].
  - intros H entry Hin. apply enumerate_certificates_spec in Hin.
    destruct Hin as [Hn [Hc [Hcheck Hcode]]].
    eapply H; [exact Hn| |exact Hcheck]. now rewrite <- Hcode.
Qed.

Definition proof_search_foundb T target bound : bool :=
  match bounded_proof_search T target bound with Some _ => true | None => false end.

Theorem proof_search_foundb_spec T target bound :
  proof_search_foundb T target bound = true <->
  exists entry, bounded_proof_search T target bound = Some entry.
Proof.
  unfold proof_search_foundb. destruct (bounded_proof_search T target bound).
  - split; eauto.
  - split; [discriminate|intros [entry H]; discriminate].
Qed.

Theorem proof_search_eventually T target :
  (exists n, Provable T (target n)) ->
  exists bound, proof_search_foundb T target bound = true.
Proof.
  intros [n H]. apply object_checker_complete in H as [cert H].
  pose proof (@enumerate_certificates_complete T target n cert H) as Hin.
  apply bounded_proof_search_complete in Hin.
  eexists. apply proof_search_foundb_spec. exact Hin.
Qed.

Theorem proof_search_eventually_iff T target :
  (exists bound, proof_search_foundb T target bound = true) <->
  exists n, Provable T (target n).
Proof.
  split; [|apply proof_search_eventually]. intros [bound H].
  apply proof_search_foundb_spec in H as [entry H].
  apply bounded_proof_search_sound in H as [_ [_ [H _]]].
  exists (entry_margin entry). eapply object_checker_sound. exact H.
Qed.

(** Only the Boolean checker is consulted by the extracted unbounded search.
    ConstructiveEpsilon proves this form of indefinite description; it does
    not postulate choice, excluded middle, or a theoremhood oracle. *)
Definition proof_search_stage T target
    (existence : exists n, Provable T (target n)) :
    {bound : nat | proof_search_foundb T target bound = true /\
      forall other, proof_search_foundb T target other = true -> bound <= other} :=
  epsilon_smallest (fun bound => proof_search_foundb T target bound = true)
    (fun bound => Bool.bool_dec (proof_search_foundb T target bound) true)
    (@proof_search_eventually T target existence).

Theorem proof_search_stage_bound T target existence n cert :
  check_proof T cert (target n) = true ->
  proj1_sig (@proof_search_stage T target existence) <=
    S (Nat.max n (N.to_nat (encode_packet_code (Packet T (target n) cert)))).
Proof.
  intro H. apply (proj2 (proj2_sig (@proof_search_stage T target existence))).
  apply proof_search_foundb_spec. eapply bounded_proof_search_complete.
  now apply enumerate_certificates_complete.
Qed.

Record CheckedFamily (T : theory) (target : nat -> formula) : Type := {
  checked_margin : nat;
  family_checked : Checked (axiom_formula T) (target checked_margin);
  family_code : N;
  family_code_exact : family_code = encode_packet_code
    (Packet T (target checked_margin) (certificate family_checked))
}.
Arguments checked_margin {T target} _.
Arguments family_checked {T target} _.
Arguments family_code {T target} _.
Arguments family_code_exact {T target} _.

Definition checked_family_of_entry T target entry
    (H : proof_search_entry_valid T target entry) : CheckedFamily T target :=
  {| checked_margin := entry_margin entry;
     family_checked := {| certificate := entry_certificate entry;
                          certificate_ok := proj1 H |};
     family_code := entry_code entry;
     family_code_exact := proj2 H |}.

Definition certified_proof_search T target
    (existence : exists n, Provable T (target n)) : CheckedFamily T target.
Proof.
  destruct (@proof_search_stage T target existence) as [bound [H _]].
  unfold proof_search_foundb in H.
  destruct (bounded_proof_search T target bound) as [entry|] eqn:E;
    [|discriminate].
  apply (@checked_family_of_entry T target entry).
  apply bounded_proof_search_sound in E. tauto.
Defined.

Theorem certified_proof_search_checked T target existence :
  check_proof T (certificate (family_checked (@certified_proof_search T target existence)))
    (target (checked_margin (@certified_proof_search T target existence))) = true.
Proof. exact (certificate_ok (family_checked (@certified_proof_search T target existence))). Qed.

Theorem checked_family_code_checked T target (result : CheckedFamily T target) :
  check_code_for T (target (checked_margin result)) (family_code result) = true.
Proof.
  rewrite (family_code_exact result), check_code_encode.
  exact (certificate_ok (family_checked result)).
Qed.

Theorem checked_family_provable T target (result : CheckedFamily T target) :
  Provable T (target (checked_margin result)).
Proof. eapply object_checker_sound. exact (certificate_ok (family_checked result)). Qed.

Definition h_margin_proof_search target
    (existence : exists n, Provable TH (target n)) : CheckedFamily TH target :=
  @certified_proof_search TH target existence.

Definition certified_single_proof T phi (derivation : Provable T phi) :
    Checked (axiom_formula T) phi :=
  family_checked (@certified_proof_search T (fun _ => phi)
    (ex_intro _ 0 derivation)).

(** The conservation statement is a named, explicit input to this adapter.
    A later proof must supply it for the actual source and target translations. *)
Definition margin_conservation (source : formula -> formula)
    (target : nat -> formula -> formula) : Prop :=
  forall phi, pi1_pred_sentenceb phi = true ->
    Provable TEA (source phi) -> exists n, Provable TH (target n phi).

Definition conservation_search_translate source target
    (conservation : margin_conservation source target)
    (phi : formula) (source_certificate : proof_data axiom_tag) :
    option (CheckedFamily TH (fun n => target n phi)).
Proof.
  destruct (Bool.bool_dec (pi1_pred_sentenceb phi) true) as [Hphi|Hphi];
    [|exact None].
  destruct (Bool.bool_dec (check_proof TEA source_certificate (source phi)) true)
    as [Hcert|Hcert]; [|exact None].
  apply Some. apply h_margin_proof_search.
  apply conservation; [exact Hphi|]. now apply object_checker_sound in Hcert.
Defined.

Theorem conservation_search_translate_total source target
    (conservation : margin_conservation source target) phi cert :
  pi1_pred_sentenceb phi = true -> check_proof TEA cert (source phi) = true ->
  exists output, conservation_search_translate conservation phi cert = Some output.
Proof.
  intros Hphi Hcert. unfold conservation_search_translate.
  destruct (Bool.bool_dec (pi1_pred_sentenceb phi) true); [|contradiction].
  destruct (Bool.bool_dec (check_proof TEA cert (source phi)) true);
    [eauto|contradiction].
Qed.

Theorem conservation_search_translate_sound source target
    (conservation : margin_conservation source target) phi cert output :
  conservation_search_translate conservation phi cert = Some output ->
  check_proof TH (certificate (family_checked output))
    (target (checked_margin output) phi) = true.
Proof. intro H. exact (certificate_ok (family_checked output)). Qed.

Theorem conservation_search_translate_source_checked source target
    (conservation : margin_conservation source target) phi cert output :
  conservation_search_translate conservation phi cert = Some output ->
  pi1_pred_sentenceb phi = true /\ check_proof TEA cert (source phi) = true.
Proof.
  unfold conservation_search_translate.
  destruct (Bool.bool_dec (pi1_pred_sentenceb phi) true); [|discriminate].
  destruct (Bool.bool_dec (check_proof TEA cert (source phi)) true);
    [auto|discriminate].
Qed.

Theorem conservation_search_translate_rejects source target
    (conservation : margin_conservation source target) phi cert :
  pi1_pred_sentenceb phi = false \/ check_proof TEA cert (source phi) = false ->
  conservation_search_translate conservation phi cert = None.
Proof.
  unfold conservation_search_translate.
  destruct (Bool.bool_dec (pi1_pred_sentenceb phi) true);
    destruct (Bool.bool_dec (check_proof TEA cert (source phi)) true);
    intros H; try reflexivity; destruct H; congruence.
Qed.

Print Assumptions proof_search_codes_spec.
Print Assumptions enumerate_certificates_spec.
Print Assumptions enumerate_certificates_complete.
Print Assumptions bounded_proof_search_sound.
Print Assumptions bounded_proof_search_none.
Print Assumptions proof_search_eventually_iff.
Print Assumptions proof_search_stage.
Print Assumptions proof_search_stage_bound.
Print Assumptions certified_proof_search.
Print Assumptions certified_single_proof.
Print Assumptions checked_family_code_checked.
Print Assumptions conservation_search_translate.
Print Assumptions conservation_search_translate_total.
Print Assumptions conservation_search_translate_sound.
Print Assumptions conservation_search_translate_source_checked.
Print Assumptions conservation_search_translate_rejects.
