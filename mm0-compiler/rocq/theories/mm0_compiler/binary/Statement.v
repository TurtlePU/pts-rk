From Stdlib Require Import Lists.List NArith.NArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0NativeSyntax.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Import Words.
Import ListNotations MM0FiniteSignature MM0NativeSyntax.
Local Open Scope N_scope.

(** Prefix constructor ordinals in the selected ground theorem. This writer uses
    UTerm with an explicit one-byte operand, also for the nullary symbol z. *)
Fixpoint heads (e : Expr) : list N :=
  match e with
  | EVar _ => [255] (* invalid in a ground statement *)
  | EZ => [0] | ES x => 1 :: heads x | EU x => 2 :: heads x
  | EV x => 3 :: heads x | EApp x y => 4 :: heads x ++ heads y
  | EPi x y => 5 :: heads x ++ heads y | ELam x y => 6 :: heads x ++ heads y
  | ENil => [7] | ECons x y z => 8 :: heads x ++ heads y ++ heads z
  end.

Fixpoint instructions (ids : list N) : bytes :=
  match ids with [] => [0] | id :: more => 112 :: id :: instructions more end.

Definition write (m a : Term nat 0) : bytes :=
  instructions (35 :: heads (quote_term m) ++ heads (quote_term a)).

(** Reading from right to left leaves one tree for each complete subexpression.
    The terminal End and the physical h at the head are checked separately. *)
Definition push id (s : option (list Expr)) :=
  match s with
  | None => None
  | Some stack => match id, stack with
    | 0, xs => Some (EZ :: xs) | 7, xs => Some (ENil :: xs)
    | 1, x :: xs => Some (ES x :: xs) | 2, x :: xs => Some (EU x :: xs)
    | 3, x :: xs => Some (EV x :: xs)
    | 4, x :: y :: xs => Some (EApp x y :: xs)
    | 5, x :: y :: xs => Some (EPi x y :: xs)
    | 6, x :: y :: xs => Some (ELam x y :: xs)
    | 8, x :: y :: z :: xs => Some (ECons x y z :: xs)
    | _, _ => None end
  end.

Fixpoint stack (input : bytes) : option (list Expr) :=
  match input with
  | [0] => Some []
  | 112 :: id :: rest => push id (stack rest)
  | _ => None end.

Definition read (input : bytes) :=
  match input with
  | 112 :: 35 :: rest => match stack rest with
    | Some [m;a] => Ground.decode (PH,[m;a]) | _ => None end
  | _ => None end.

Lemma stack_instructions xs :
  stack (instructions xs) = fold_right push (Some []) xs.
Proof. induction xs; cbn [instructions stack fold_right]; congruence. Qed.

Lemma nat_heads n s :
  fold_right push (Some s) (heads (quote_nat n)) = Some (quote_nat n :: s).
Proof. induction n; cbn [quote_nat heads fold_right]; rewrite ?IHn; reflexivity. Qed.

Lemma term_heads {n} (t : Term nat n) s :
  fold_right push (Some s) (heads (quote_term t)) = Some (quote_term t :: s).
Proof.
  revert s; induction t; intro s; cbn [quote_term heads fold_right];
    rewrite ?fold_right_app, ?nat_heads, ?IHt2, ?IHt1; reflexivity.
Qed.

Theorem read_write m a : read (write m a) = Some (m,a).
Proof.
  unfold read, write. cbn [instructions]. rewrite stack_instructions, fold_right_app,
    !term_heads. cbn [Ground.decode]; now rewrite !decode_quote_term.
Qed.

Print Assumptions read_write.
