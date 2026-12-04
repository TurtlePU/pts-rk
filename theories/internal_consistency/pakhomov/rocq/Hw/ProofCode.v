(** Version-one proof packets and numerical proof codes.

    The numerical code is a binary natural number, not an extracted machine
    integer.  All typed data fields, including unused axiom-tag fields, are
    retained.  A canonical re-encoding check prevents alternate spellings.
    These are metatheoretic algorithms and theorems; an EA graph formula for
    this checker is a separate obligation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec.
Import ListNotations.
Set Implicit Arguments.

Record proof_packet : Type := Packet {
  packet_theory : theory;
  packet_target : formula;
  packet_proof : proof_data axiom_tag
}.

Definition wire_version : nat := 1.
Definition enc_packet (p : proof_packet) : code_tree :=
  Fork (Atom wire_version)
    (Fork (enc_theory (packet_theory p))
      (Fork (enc_formula (packet_target p)) (enc_proof (packet_proof p)))).

Definition dec_packet (t : code_tree) : option proof_packet :=
  match t with
  | Fork (Atom 1) (Fork T (Fork phi d)) =>
      match dec_theory T, dec_formula phi, dec_proof d with
      | Some T', Some phi', Some d' => Some (Packet T' phi' d')
      | _, _, _ => None
      end
  | _ => None
  end.

Theorem packet_decode_encode p : dec_packet (enc_packet p) = Some p.
Proof.
  destruct p as [T phi d]. cbn [enc_packet dec_packet wire_version].
  rewrite theory_decode_encode, formula_decode_encode, proof_decode_encode.
  reflexivity.
Qed.

Theorem enc_packet_injective p q : enc_packet p = enc_packet q -> p = q.
Proof.
  intro H. apply (f_equal dec_packet) in H.
  rewrite !packet_decode_encode in H. now inversion H.
Qed.

Definition encode_packet_bits (p : proof_packet) : list bool := tree_bits (enc_packet p).
Definition bit_string_eq_dec := list_eq_dec Bool.bool_dec.
Definition decode_packet_bits (bs : list bool) : option proof_packet :=
  match decode_tree bs with
  | Some t =>
      match dec_packet t with
      | Some p => if bit_string_eq_dec (encode_packet_bits p) bs then Some p else None
      | None => None
      end
  | None => None
  end.

Theorem packet_bits_roundtrip p : decode_packet_bits (encode_packet_bits p) = Some p.
Proof.
  unfold decode_packet_bits, encode_packet_bits at 1.
  rewrite tree_decode_encode, packet_decode_encode.
  destruct (bit_string_eq_dec (encode_packet_bits p) (encode_packet_bits p)); congruence.
Qed.

Theorem packet_bits_canonical bs p :
  decode_packet_bits bs = Some p -> bs = encode_packet_bits p.
Proof.
  unfold decode_packet_bits.
  destruct (decode_tree bs) as [t|]; [|discriminate].
  destruct (dec_packet t) as [q|]; [|discriminate].
  destruct (bit_string_eq_dec (encode_packet_bits q) bs); [|discriminate].
  intro H; inversion H; subst; congruence.
Qed.

Theorem packet_bits_iff bs p :
  decode_packet_bits bs = Some p <-> bs = encode_packet_bits p.
Proof. split; [apply packet_bits_canonical|intro H; subst; apply packet_bits_roundtrip]. Qed.

Theorem packet_bits_injective p q : encode_packet_bits p = encode_packet_bits q -> p = q.
Proof.
  unfold encode_packet_bits. intro H; apply tree_bits_injective in H.
  now apply enc_packet_injective.
Qed.

Theorem packet_bits_prefix_free p q suffix :
  encode_packet_bits p ++ suffix = encode_packet_bits q -> p = q /\ suffix = [].
Proof.
  unfold encode_packet_bits. intro H.
  apply tree_bits_prefix_free in H as [Hp Hs].
  split; [now apply enc_packet_injective|exact Hs].
Qed.

Theorem packet_bits_reject_trailing p suffix : suffix <> [] ->
  decode_packet_bits (encode_packet_bits p ++ suffix) = None.
Proof.
  intro Hs. destruct (decode_packet_bits (encode_packet_bits p ++ suffix)) as [q|] eqn:E;
    [|reflexivity].
  apply packet_bits_canonical in E. apply packet_bits_prefix_free in E as [_ E].
  contradiction.
Qed.

Theorem packet_bits_reject_truncation p prefix suffix :
  prefix ++ suffix = encode_packet_bits p -> suffix <> [] ->
  decode_packet_bits prefix = None.
Proof.
  intros E Hs. destruct (decode_packet_bits prefix) as [q|] eqn:H; [|reflexivity].
  apply packet_bits_canonical in H. rewrite H in E.
  apply packet_bits_prefix_free in E as [_ E]. contradiction.
Qed.

Definition encode_packet_code (p : proof_packet) : N := Npos (bits_code (encode_packet_bits p)).

(* Tail-recursive traversal of the binary numeral.  The equality below keeps
   this implementation choice outside the frozen mathematical wire format. *)
Fixpoint code_bits_acc (p : positive) (suffix : list bool) : list bool :=
  match p with
  | xH => suffix
  | xO q => code_bits_acc q (false :: suffix)
  | xI q => code_bits_acc q (true :: suffix)
  end.
Lemma code_bits_acc_spec p suffix : code_bits_acc p suffix = code_bits p ++ suffix.
Proof.
  revert suffix. induction p; intro suffix; cbn [code_bits_acc code_bits];
    rewrite ?IHp; try rewrite <- app_assoc; reflexivity.
Qed.
Definition code_bits_linear p := code_bits_acc p [].
Lemma code_bits_linear_spec p : code_bits_linear p = code_bits p.
Proof. unfold code_bits_linear. rewrite code_bits_acc_spec, app_nil_r. reflexivity. Qed.

Definition decode_packet_code (c : N) : option proof_packet :=
  match c with N0 => None | Npos p => decode_packet_bits (code_bits_linear p) end.

Theorem packet_code_roundtrip p : decode_packet_code (encode_packet_code p) = Some p.
Proof.
  unfold decode_packet_code, encode_packet_code.
  rewrite code_bits_linear_spec, code_bits_bits_code. apply packet_bits_roundtrip.
Qed.

Theorem packet_code_canonical c p :
  decode_packet_code c = Some p -> c = encode_packet_code p.
Proof.
  destruct c as [|c]; [discriminate|]. cbn [decode_packet_code].
  rewrite code_bits_linear_spec. intro H; apply packet_bits_canonical in H.
  unfold encode_packet_code. rewrite <- H, bits_code_code_bits. reflexivity.
Qed.

Theorem packet_code_iff c p :
  decode_packet_code c = Some p <-> c = encode_packet_code p.
Proof. split; [apply packet_code_canonical|intro H; subst; apply packet_code_roundtrip]. Qed.

Theorem packet_code_injective p q : encode_packet_code p = encode_packet_code q -> p = q.
Proof.
  intro H. apply (f_equal decode_packet_code) in H.
  rewrite !packet_code_roundtrip in H. now inversion H.
Qed.

Definition theory_eq_dec (T U : theory) : {T = U} + {T <> U}.
Proof. decide equality. Defined.
Definition theory_eqb (T U : theory) := if theory_eq_dec T U then true else false.
Lemma theory_eqb_eq T U : theory_eqb T U = true <-> T = U.
Proof. unfold theory_eqb; destruct (theory_eq_dec T U); split; congruence. Qed.

Definition check_packet (p : proof_packet) :=
  check_proof (packet_theory p) (packet_proof p) (packet_target p).
Definition check_packet_bits (bs : list bool) :=
  match decode_packet_bits bs with Some p => check_packet p | None => false end.
Definition check_code_for (T : theory) (phi : formula) (c : N) : bool :=
  match decode_packet_code c with
  | Some p => theory_eqb (packet_theory p) T &&
      formula_eqb (packet_target p) phi && check_packet p
  | None => false
  end.

Theorem check_bits_encode p : check_packet_bits (encode_packet_bits p) = check_packet p.
Proof. unfold check_packet_bits. now rewrite packet_bits_roundtrip. Qed.

Theorem check_code_encode T phi d :
  check_code_for T phi (encode_packet_code (Packet T phi d)) = check_proof T d phi.
Proof.
  unfold check_code_for. rewrite packet_code_roundtrip. cbn.
  assert (H : theory_eqb T T = true) by (apply theory_eqb_eq; reflexivity).
  rewrite H, formula_eqb_refl. reflexivity.
Qed.

Theorem code_checker_sound T phi c : check_code_for T phi c = true -> Provable T phi.
Proof.
  unfold check_code_for.
  destruct (decode_packet_code c) as [[U psi d]|]; [|discriminate].
  cbn [packet_theory packet_target check_packet packet_proof].
  rewrite !andb_true_iff. intros [[HT Hp] Hd].
  apply theory_eqb_eq in HT. apply formula_eqb_eq in Hp. subst.
  eapply object_checker_sound; exact Hd.
Qed.

Theorem code_checker_complete T phi :
  Provable T phi -> exists c, check_code_for T phi c = true.
Proof.
  intro H. apply object_checker_complete in H as [d Hd].
  exists (encode_packet_code (Packet T phi d)). now rewrite check_code_encode.
Qed.

Theorem code_checker_correct T phi :
  Provable T phi <-> exists c, check_code_for T phi c = true.
Proof.
  split; [apply code_checker_complete|intros [c H]; eapply code_checker_sound; exact H].
Qed.

Theorem accepted_code_witness T phi c : check_code_for T phi c = true ->
  exists d, c = encode_packet_code (Packet T phi d) /\ check_proof T d phi = true.
Proof.
  unfold check_code_for.
  destruct (decode_packet_code c) as [[U psi d]|] eqn:E; [|discriminate].
  cbn [packet_theory packet_target check_packet packet_proof].
  rewrite !andb_true_iff. intros [[HT Hp] Hd].
  apply theory_eqb_eq in HT. apply formula_eqb_eq in Hp. subst U psi.
  exists d. split; [now apply packet_code_canonical in E|exact Hd].
Qed.

Definition validated_decode (T : theory) (phi : formula) (c : N) :
    option (proof_data axiom_tag) :=
  match decode_packet_code c with
  | Some p => if theory_eqb (packet_theory p) T &&
      formula_eqb (packet_target p) phi && check_packet p
      then Some (packet_proof p) else None
  | None => None
  end.

Theorem validated_decode_sound T phi c d : validated_decode T phi c = Some d ->
  check_proof T d phi = true /\ c = encode_packet_code (Packet T phi d).
Proof.
  unfold validated_decode.
  destruct (decode_packet_code c) as [[U psi e]|] eqn:E; [|discriminate].
  change ((if theory_eqb U T && formula_eqb psi phi && check_proof U e psi
           then Some e else None) = Some d ->
    check_proof T d phi = true /\ c = encode_packet_code (Packet T phi d)).
  destruct (theory_eqb U T && formula_eqb psi phi && check_proof U e psi) eqn:H;
    [|discriminate].
  intro Hd; inversion Hd; subst e. apply andb_true_iff in H as [H Hc].
  apply andb_true_iff in H as [HT Hp].
  apply theory_eqb_eq in HT. apply formula_eqb_eq in Hp. subst.
  split; [exact Hc|now apply packet_code_canonical in E].
Qed.

Theorem validated_decode_roundtrip T phi d : check_proof T d phi = true ->
  validated_decode T phi (encode_packet_code (Packet T phi d)) = Some d.
Proof.
  intro H. unfold validated_decode. rewrite packet_code_roundtrip.
  change ((if theory_eqb T T && formula_eqb phi phi && check_proof T d phi
           then Some d else None) = Some d).
  assert (HT : theory_eqb T T = true) by (apply theory_eqb_eq; reflexivity).
  now rewrite HT, formula_eqb_refl, H.
Qed.

Record CheckedCode (T : theory) (phi : formula) : Type := {
  checked_code : N;
  checked_code_ok : check_code_for T phi checked_code = true
}.

(* The selected closed contradiction is fixed as syntax.  This executable
   recognizer is not being presented as an EA object-language formula. *)
Definition contradiction : formula := Ex (Not (Eq (Var 0) (Var 0))).
Definition check_h_contradiction_code := check_code_for THFinite contradiction.
Example contradiction_closed : closed contradiction = true.
Proof. reflexivity. Qed.
Example contradiction_in_h : formula_wf THFinite contradiction = true.
Proof. reflexivity. Qed.

Definition formula_bit_length (p : formula) := length (tree_bits (enc_formula p)).
Definition packet_bit_length (p : proof_packet) := length (encode_packet_bits p).

Lemma fork_left_bit_bound a b : length (tree_bits a) <= length (tree_bits (Fork a b)).
Proof. cbn [tree_bits length]. rewrite length_app. lia. Qed.
Lemma fork_right_bit_bound a b : length (tree_bits b) <= length (tree_bits (Fork a b)).
Proof. cbn [tree_bits length]. rewrite length_app. lia. Qed.

Lemma proof_claim_bit_bound d l : In l d ->
  formula_bit_length (claim l) <= length (tree_bits (enc_proof d)).
Proof.
  induction d as [|h d IH]; cbn [In]; [contradiction|]. intros [H|H].
  - subst h. unfold formula_bit_length. cbn [enc_proof].
    eapply Nat.le_trans; [|apply fork_left_bit_bound].
    unfold enc_line. apply fork_left_bit_bound.
  - cbn [enc_proof]. eapply Nat.le_trans; [exact (IH H)|apply fork_right_bit_bound].
Qed.

Lemma packet_target_bit_bound p : formula_bit_length (packet_target p) <= packet_bit_length p.
Proof.
  unfold formula_bit_length, packet_bit_length, encode_packet_bits, enc_packet.
  eapply Nat.le_trans; [apply fork_left_bit_bound|].
  eapply Nat.le_trans; apply fork_right_bit_bound.
Qed.

Lemma packet_proof_bit_bound p :
  length (tree_bits (enc_proof (packet_proof p))) <= packet_bit_length p.
Proof.
  unfold packet_bit_length, encode_packet_bits, enc_packet.
  eapply Nat.le_trans; [apply fork_right_bit_bound|].
  eapply Nat.le_trans; apply fork_right_bit_bound.
Qed.

Lemma packet_bit_length_positive p : 0 < packet_bit_length p.
Proof. unfold packet_bit_length, encode_packet_bits, enc_packet. cbn [tree_bits length]; lia. Qed.

Theorem packet_code_bounds p :
  2 ^ packet_bit_length p <= N.to_nat (encode_packet_code p) <
  2 ^ S (packet_bit_length p).
Proof. unfold packet_bit_length, encode_packet_code. apply bits_code_bounds. Qed.

Theorem packet_code_twice_bits p :
  2 * packet_bit_length p <= N.to_nat (encode_packet_code p).
Proof. apply bits_code_twice_length. apply packet_bit_length_positive. Qed.

Theorem packet_code_target_bound p :
  2 * formula_bit_length (packet_target p) <= N.to_nat (encode_packet_code p).
Proof. pose proof (packet_target_bit_bound p). pose proof (packet_code_twice_bits p). lia. Qed.

Theorem packet_code_claim_bound p l : In l (packet_proof p) ->
  2 * formula_bit_length (claim l) <= N.to_nat (encode_packet_code p).
Proof.
  intro H. pose proof (@proof_claim_bit_bound (packet_proof p) l H).
  pose proof (packet_proof_bit_bound p). pose proof (packet_code_twice_bits p). lia.
Qed.

Lemma formula_nodes_le_bits phi : formula_size phi <= formula_bit_length phi.
Proof.
  unfold formula_bit_length. eapply Nat.le_trans; [apply enc_formula_size|apply tree_nodes_le_bits].
Qed.

Theorem packet_code_claim_nodes_bound p l : In l (packet_proof p) ->
  2 * formula_size (claim l) <= N.to_nat (encode_packet_code p).
Proof.
  intro H. pose proof (@packet_code_claim_bound p l H).
  pose proof (formula_nodes_le_bits (claim l)). lia.
Qed.

Theorem packet_code_payload_bound p :
  tree_max_atom (enc_packet p) < N.to_nat (encode_packet_code p).
Proof. apply tree_code_atom_bound. Qed.

Theorem packet_code_proof_length_bound p :
  2 * length (packet_proof p) <= N.to_nat (encode_packet_code p).
Proof.
  pose proof (proof_length_bound (packet_proof p)).
  pose proof (tree_nodes_le_bits (enc_proof (packet_proof p))).
  pose proof (packet_proof_bit_bound p). pose proof (packet_code_twice_bits p). lia.
Qed.

Theorem decoded_code_claim_bound c p l :
  decode_packet_code c = Some p -> In l (packet_proof p) ->
  2 * formula_bit_length (claim l) <= N.to_nat c.
Proof.
  intro H; apply packet_code_canonical in H. subst c. apply packet_code_claim_bound.
Qed.

Theorem accepted_code_target_bound T phi c : check_code_for T phi c = true ->
  2 * formula_bit_length phi <= N.to_nat c.
Proof.
  intro H; apply accepted_code_witness in H as [d [H _]]. subst c.
  exact (packet_code_target_bound (Packet T phi d)).
Qed.

Lemma check_lines_axiom_witness T previous d l a :
  check_lines (axiom_formula T) previous d = true -> In l d ->
  reason l = Ax a -> axiom_formula T a = Some (claim l).
Proof.
  revert previous. induction d as [|h d IH]; intros previous H Hin Hr;
    [contradiction|].
  cbn [check_lines] in H. apply andb_true_iff in H as [Hh Hd].
  destruct Hin as [Hl|Hl].
  - subst h. unfold check_line in Hh. rewrite Hr in Hh.
    destruct (axiom_formula T a) as [q|] eqn:E; [|discriminate].
    apply formula_eqb_eq in Hh. now subst.
  - eapply IH; eassumption.
Qed.

Theorem packet_numeral_index_bound p l n :
  check_packet p = true -> In l (packet_proof p) -> reason l = Ax (HNumeral n) ->
  2 * (8 + 34 * n) <= N.to_nat (encode_packet_code p).
Proof.
  intros H Hin Hr.
  assert (Ha : axiom_formula (packet_theory p) (HNumeral n) = Some (claim l)).
  { eapply check_lines_axiom_witness; [|exact Hin|exact Hr].
    unfold check_packet, check_proof in H.
    exact (check_valid (axiom_formula (packet_theory p)) (packet_proof p) (packet_target p) H). }
  apply numeral_guard in Ha as [_ He]. subst.
  pose proof (@packet_code_claim_nodes_bound p l Hin) as Hb.
  rewrite He, numeral_sentence_size in Hb. exact Hb.
Qed.

Theorem decoded_numeral_index_bound c p l n :
  decode_packet_code c = Some p -> check_packet p = true ->
  In l (packet_proof p) -> reason l = Ax (HNumeral n) ->
  2 * (8 + 34 * n) <= N.to_nat c.
Proof.
  intro H; apply packet_code_canonical in H. subst c. apply packet_numeral_index_bound.
Qed.

Print Assumptions packet_bits_roundtrip.
Print Assumptions packet_bits_canonical.
Print Assumptions packet_bits_prefix_free.
Print Assumptions packet_code_roundtrip.
Print Assumptions packet_code_canonical.
Print Assumptions code_checker_correct.
Print Assumptions accepted_code_witness.
Print Assumptions validated_decode_sound.
Print Assumptions packet_code_bounds.
Print Assumptions packet_code_claim_bound.
Print Assumptions packet_numeral_index_bound.
Print Assumptions accepted_code_target_bound.
Print Assumptions packet_code_payload_bound.
