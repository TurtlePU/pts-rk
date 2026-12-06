(** Inclusion of base H in the finite-numeral extension on the actual
    version-one proof packets. The theorem compares the checkers on *all*
    line lists, including malformed ones and lines unused by the last step. *)
From Stdlib Require Import Bool.Bool Lists.List NArith.NArith.
From Hw Require Import Syntax Hilbert Theories ProofCode.

Definition base_reason (why : justification axiom_tag) : bool :=
  match why with Ax (HNumeral _) => false | _ => true end.

Local Lemma same_term_language t : term_wf TH t = term_wf THFinite t.
Proof. induction t; cbn; now rewrite ?IHt, ?IHt1, ?IHt2. Qed.

Local Lemma same_formula_language p : formula_wf TH p = formula_wf THFinite p.
Proof.
  induction p; cbn; now rewrite ?same_term_language, ?IHp, ?IHp1, ?IHp2.
Qed.

Local Lemma same_base_axiom a : base_reason (Ax a) = true ->
  axiom_formula TH a = axiom_formula THFinite a.
Proof.
  intro Ha. unfold axiom_formula.
  assert (Hraw : raw_axiom TH a = raw_axiom THFinite a)
    by (destruct a; first [reflexivity | discriminate]).
  rewrite Hraw. destruct (raw_axiom THFinite a); [now rewrite same_formula_language|easy].
Qed.

Local Lemma line_check previous l :
  check_line (axiom_formula TH) previous l =
  (base_reason (reason l) && check_line (axiom_formula THFinite) previous l).
Proof.
  destruct l as [p [a|i j|i]]; [|reflexivity|reflexivity].
  destruct (base_reason (Ax a)) eqn:Ha.
  - cbn [check_line reason claim]. rewrite Ha, (same_base_axiom a Ha). reflexivity.
  - destruct a; discriminate || reflexivity.
Qed.

Local Lemma lines_check previous d :
  check_lines (axiom_formula TH) previous d =
  (forallb (fun l => base_reason (reason l)) d &&
   check_lines (axiom_formula THFinite) previous d).
Proof.
  revert previous. induction d as [|l d IH]; intro previous; [reflexivity|].
  cbn [forallb check_lines]. rewrite line_check, IH.
  destruct (base_reason (reason l)), (check_line (axiom_formula THFinite) previous l),
    (forallb (fun l => base_reason (reason l)) d); reflexivity.
Qed.

Theorem base_check_exact d p :
  check_proof TH d p =
  (forallb (fun l => base_reason (reason l)) d && check_proof THFinite d p).
Proof. unfold check_proof, check. rewrite lines_check, andb_assoc. reflexivity. Qed.

Corollary include_proof d p : check_proof TH d p = true ->
  check_proof THFinite d p = true.
Proof. rewrite base_check_exact, andb_true_iff. tauto. Qed.

(** The theory tag is encoded inside the packet. Validate the input tag,
    conclusion and proof before emitting the same line list under tag 2. *)
Definition include_code (p : formula) (c : N) : option N :=
  option_map (fun d => encode_packet_code (Packet THFinite p d))
    (validated_decode TH p c).

Theorem include_code_exact p c out : include_code p c = Some out <->
  exists d, check_proof TH d p = true /\
    c = encode_packet_code (Packet TH p d) /\
    out = encode_packet_code (Packet THFinite p d).
Proof.
  unfold include_code. split.
  - destruct (validated_decode TH p c) as [d|] eqn:Hd; cbn; try discriminate.
    intro H. inversion H; subst. apply validated_decode_sound in Hd. exists d. tauto.
  - intros [d [Hd [-> ->]]]. now rewrite validated_decode_roundtrip.
Qed.

Theorem include_accepted_code p c : check_code_for TH p c = true ->
  exists out, include_code p c = Some out /\ check_code_for THFinite p out = true.
Proof.
  intro H. apply accepted_code_witness in H as [d [-> Hd]].
  exists (encode_packet_code (Packet THFinite p d)). split.
  - apply include_code_exact. exists d. auto.
  - rewrite check_code_encode. now apply include_proof.
Qed.

Print Assumptions base_check_exact.
Print Assumptions include_proof.
Print Assumptions include_code_exact.
Print Assumptions include_accepted_code.
