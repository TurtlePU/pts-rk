(** An effective enumeration of HFinite's axioms and an explicit finite
    model for each initial segment. The enumerator uses Hw's own tag codes. *)
From Stdlib Require Import Arith.PeanoNat PArith.PArith Lists.List Lia.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec HSetoidSemantics.
From AppendixA Require Import FiniteModel.
Import ListNotations.

Definition code_of_tag a := tree_code (enc_axiom a).

Definition tag_at (c : positive) : option axiom_tag :=
  match decode_code c with
  | Some t =>
    match dec_axiom t with
    | Some a => if Pos.eqb (code_of_tag a) c then Some a else None
    | None => None
    end
  | None => None
  end.

Lemma tag_at_exact c a : tag_at c = Some a <-> c = code_of_tag a.
Proof.
  split.
  - unfold tag_at. destruct (decode_code c) as [t|]; try discriminate.
    destruct (dec_axiom t) as [b|]; try discriminate.
    destruct (Pos.eqb (code_of_tag b) c) eqn:E; [|discriminate].
    intros [= <-]. symmetry; now apply Pos.eqb_eq.
  - intros ->. unfold tag_at, code_of_tag.
    now rewrite tree_code_roundtrip, axiom_decode_encode, Pos.eqb_refl.
Qed.

Definition axiom_at n :=
  match tag_at (Pos.of_nat (S n)) with
  | Some a => axiom_formula THFinite a
  | None => None
  end.

Theorem enumerates p : accepted p <-> exists n, axiom_at n = Some p.
Proof.
  split.
  - intros [a H]. set (c := code_of_tag a).
    exists (Nat.pred (Pos.to_nat c)). unfold axiom_at.
    replace (S (Nat.pred (Pos.to_nat c))) with (Pos.to_nat c)
      by (pose proof (Pos2Nat.is_pos c); lia).
    rewrite Pos2Nat.id, (proj2 (tag_at_exact c a) eq_refl). exact H.
  - intros [n H]. unfold axiom_at in H.
    destruct (tag_at _) as [a|]; [now exists a|discriminate].
Qed.

Lemma height_below_code a : tag_height a < Pos.to_nat (code_of_tag a).
Proof.
  pose proof (tree_code_atom_bound (enc_axiom a)) as H.
  unfold code_of_tag. destruct a; try apply Pos2Nat.is_pos.
  eapply Nat.le_lt_trans; [apply (Nat.le_max_r 18 _)|exact H].
Qed.

Theorem prefix_valid k n p : n <= k -> axiom_at n = Some p ->
  forall rho, hs_formula_denote (model k) rho p.
Proof.
  unfold axiom_at. destruct (tag_at (Pos.of_nat (S n))) as [a|] eqn:E;
    [|discriminate]. intros Hn Ha; apply axiom_valid with a; [|exact Ha].
  apply tag_at_exact in E. pose proof (height_below_code a) as H.
  rewrite <- E, Nat2Pos.id in H by lia. lia.
Qed.

Theorem effective_finite_fragment k :
  hs_model (model k) /\ NoDup (elements k) /\
  (forall x, In x (elements k)) /\
  forall n p, n <= k -> axiom_at n = Some p ->
    forall rho, hs_formula_denote (model k) rho p.
Proof.
  split; [apply base_model|]. split; [apply elements_nodup|].
  split; [apply elements_cover|apply prefix_valid].
Qed.

Print Assumptions enumerates.
Print Assumptions effective_finite_fragment.

(** One model for the very same checked packet, with height read from its
    axiom lines. Unused lines are included in the maximum. *)
From Hw Require Import Hilbert.

Definition line_height (l : line axiom_tag) :=
  match reason l with Ax a => tag_height a | _ => 0 end.
Definition proof_height (d : proof_data axiom_tag) :=
  fold_right (fun l h => Nat.max (line_height l) h) 0 d.
Definition bounded_axiom k tag :=
  if tag_height tag <=? k then axiom_formula THFinite tag else None.

Lemma lines_preserved d k previous : proof_height d <= k ->
  check_lines (axiom_formula THFinite) previous d =
  check_lines (bounded_axiom k) previous d.
Proof.
  revert previous. induction d as [|[p why] ds IH]; intros previous H; [reflexivity|].
  change (Nat.max (line_height (Line p why)) (proof_height ds) <= k) in H.
  cbn [check_lines]. rewrite <- IH by lia.
  destruct why as [a|i j|i]; [|reflexivity|reflexivity].
  unfold check_line, bounded_axiom; cbn [claim reason].
  replace (tag_height a <=? k) with true; [reflexivity|].
  symmetry; apply Nat.leb_le. change (Nat.max (tag_height a) (proof_height ds) <= k) in H.
  lia.
Qed.

Theorem packet_model d p : check_proof THFinite d p = true ->
  forall rho, hs_formula_denote (model (proof_height d)) rho p.
Proof.
  set (k := proof_height d).
  intro ok. assert (valid : derives (bounded_axiom k) p).
  { apply (check_sound _ d). unfold check_proof, check in ok. unfold check.
    now rewrite <- lines_preserved by (unfold k; apply Nat.le_refl). }
  clear ok. induction valid as [a q H|q r _ HI _ Hq|q _ Hq].
  - unfold bounded_axiom in H. destruct (tag_height a <=? k) eqn:E; [|discriminate].
    apply Nat.leb_le in E. exact (axiom_valid k a q E H).
  - intro rho. exact (HI rho (Hq rho)).
  - intros rho x. apply Hq.
Qed.

Print Assumptions packet_model.
