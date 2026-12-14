From Stdlib Require Import Lists.List NArith.NArith micromega.Lia.
From PTSrk.MM0Compiler.Binary Require Import Words.
Import ListNotations.
Local Open Scope N_scope.

Definition instruction := (N * N)%type.

(** The selected theorem is closed and uses earlier public axioms only.
    No Hyp, Dummy, or Sorry. Conversion instructions have zero operands. *)
Definition valid (i : instruction) : bool :=
  let '(op,arg) := i in
  match op with
  | 16 | 17 => arg <? 36
  | 18 => arg <? 4294967296
  | 20 | 21 => arg <? 55
  | 23 | 24 | 25 | 26 | 27 | 28 | 30 | 31 => arg =? 0
  | _ => false end.

Lemma ranges op arg : valid (op,arg) = true -> op < 64 /\ arg < 4294967296.
Proof.
  unfold valid. destruct op as [|p]; [discriminate|].
  repeat match goal with |- context [match ?p with xI _ => _ | _ => _ end] =>
    destruct p end; try discriminate; intro H;
    first [apply N.ltb_lt in H | apply N.eqb_eq in H]; split; lia.
Qed.

Fixpoint write (ops : list instruction) : bytes :=
  match ops with [] => [0] | (op,arg)::rest => command op arg ++ write rest end.

Fixpoint scan fuel (input : bytes) : option (list instruction) :=
  match fuel with
  | O => None
  | S k => match next input with
    | Some (0,0,[]) => Some []
    | Some (op,v,rest) => if valid (op,v) then
         option_map (cons (op,v)) (scan k rest) else None
    | None => None end
  end.

Definition read (input : bytes) := scan (length input) input.

Lemma scan_write ops fuel : (length ops < fuel)%nat -> forallb valid ops = true ->
  scan fuel (write ops) = Some ops.
Proof.
  revert fuel; induction ops as [|[op v] rest IH]; intros [|k] enough ok;
    cbn [length] in enough; try lia; [reflexivity|].
  cbn [forallb] in ok; apply Bool.andb_true_iff in ok as [H Hs].
  pose proof (ranges _ _ H) as [Ho Hv].
  cbn [write scan]; rewrite next_command by assumption.
  destruct op as [|p]; [discriminate|]. rewrite H, IH; auto; lia.
Qed.

Theorem read_write ops : forallb valid ops = true -> read (write ops) = Some ops.
Proof.
  intro H; apply scan_write; auto. clear H.
  induction ops as [|[op v] rest IH]; cbn [write length]; [lia|].
  rewrite length_app; cbn [command length]; lia.
Qed.

Print Assumptions read_write.
