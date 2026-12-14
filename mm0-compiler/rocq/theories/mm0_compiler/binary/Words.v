From Stdlib Require Import Lists.List NArith.NArith micromega.Lia.
Import ListNotations.
Local Open Scope N_scope.

(** MMB v1 encodes the low six bits of the command in the first byte.
    Its two high bits select 0, 1, 2, or 4 little-endian operand bytes. *)
Definition bytes := list N.

Fixpoint digits (width : nat) (value : N) : bytes :=
  match width with
  | O => []
  | S k => (value mod 256) :: digits k (value / 256)
  end.

Fixpoint number (width : nat) (input : bytes) : option (N * bytes) :=
  match width, input with
  | O, _ => Some (0,input)
  | S k, b :: tail =>
      if b <? 256 then
        match number k tail with
        | Some (hi,rest) => Some (b + 256 * hi,rest)
        | None => None end
      else None
  | _, _ => None
  end.

Lemma number_digits width value tail :
  value < 256 ^ N.of_nat width ->
  number width (digits width value ++ tail) = Some (value,tail).
Proof.
  revert value; induction width as [|w IH]; intros v bound.
  - cbn in bound; assert (v=0) by lia; now subst.
  - rewrite Nat2N.inj_succ, N.pow_succ_r' in bound.
    cbn [digits app number].
    rewrite (proj2 (N.ltb_lt _ _) (N.mod_lt v 256 ltac:(discriminate))).
    rewrite IH by (apply N.div_lt_upper_bound; lia).
    rewrite N.add_comm, <- N.div_mod'. reflexivity.
Qed.

Lemma digits_length width v : length (digits width v) = width.
Proof. revert v; induction width; intros; cbn [digits length]; auto. Qed.

Definition width (v : N) : nat :=
  if v =? 0 then 0%nat else if v <? 256 then 1%nat
  else if v <? 65536 then 2%nat else 4%nat.

Definition header (w : nat) : N :=
  match w with O => 0 | S O => 64 | S (S O) => 128 | _ => 192 end.

Definition command (op v : N) : bytes := (header (width v) + op) :: digits (width v) v.

Definition next (input : bytes) : option (N * N * bytes) :=
  match input with
  | [] => None
  | b :: tail =>
      let w := if b <? 64 then 0%nat else if b <? 128 then 1%nat
               else if b <? 192 then 2%nat else 4%nat in
      if b <? 256 then
        match number w tail with
        | Some (v,rest) => Some (b - header w,v,rest)
        | None => None end
      else None
  end.

Theorem next_command op v tail : op < 64 -> v < 4294967296 ->
  next (command op v ++ tail) = Some (op,v,tail).
Proof.
  intros Hop Hv; unfold command, width.
  destruct (v =? 0) eqn:E0; [apply N.eqb_eq in E0; subst v|];
    repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
    cbn [app next header];
    repeat match goal with
    | H : (_ <? _) = true |- _ => apply N.ltb_lt in H
    | H : (_ <? _) = false |- _ => apply N.ltb_ge in H
    | |- context [(?a <? ?b)] =>
        first [rewrite (proj2 (N.ltb_lt a b) ltac:(lia))
              |rewrite (proj2 (N.ltb_ge a b) ltac:(lia))]
    end;
    rewrite number_digits by (cbv [N.of_nat N.pow]; lia);
    cbn [header]; repeat f_equal; lia.
Qed.

Print Assumptions next_command.
