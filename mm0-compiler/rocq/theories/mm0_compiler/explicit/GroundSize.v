From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.ExplicitPTS Require Import Judgment.
From PTSrk.MM0Compiler.Explicit Require Wire Ground.
Import ListNotations.

(** The public descriptor grammar. Prefix type and postfix formation have
    the same fields, with the product opcode on opposite sides of its children. *)
Inductive descriptor : nat -> Type :=
| sort {n} (rank : nat) : descriptor n
| var {n} (i : Fin n) : descriptor n
| product {n} (a : descriptor n) (b : descriptor (S n)) : descriptor n.
Fixpoint formation {n} (t : descriptor n) : explicit n :=
  match t with sort r => universe r | var i => variable i
  | product a b => Judgment.product (formation a) (formation b) end.
Definition raw {n} (t : descriptor n) := Wire.raw (erase (formation t)).

Record line := {
  globals : nat; locals : nat; atom : nat;
  declarations : Fin globals -> option Ground.row; hypotheses : Fin locals -> option nat;
  global_id : Fin globals -> nat; local_id : Fin locals -> nat;
  origin : Ground.trace declarations hypotheses atom;
  domain : option (descriptor 0); goal : descriptor 0
}.
Definition body l := Ground.fields (declarations l) (global_id l) (local_id l) (origin l).
Definition count l := Ground.instructions (declarations l) (origin l).
Definition classifier l := match domain l with
  | None => raw (goal l) | Some a => Wire.tag 4 :: raw a ++ raw (goal l) end.
Definition postfix l := match domain l with
  | None => body l
  | Some a => Wire.evidence (formation a) ++ body l ++ Wire.tag 3 :: raw (goal l)
  end.
Definition row_bytes l := postfix l ++ Wire.tag 8 :: classifier l.

Section Bound.
Variable width : nat -> nat.
Hypothesis width_bounds : forall i, 1 <= width i <= 16.
Local Abbreviation size := (Wire.size width).
Lemma formation_size {n} (a : descriptor n) : size (Wire.evidence (formation a)) = size (raw a).
Proof.
  induction a; cbn [formation raw erase Wire.raw Wire.evidence]; try reflexivity.
  rewrite !Wire.size_app. cbn [Wire.size fold_right]; rewrite Wire.size_app.
  unfold raw in *; lia.
Qed.
Definition small L l := size (raw (goal l)) <= L /\
  match domain l with Some a => size (raw a) <= L | None => True end.
Theorem line_bound L l : small L l ->
  size (row_bytes l) <= 17*count l + 4*L + 3 /\ size (classifier l) <= 2*L+1.
Proof.
  pose proof (Ground.trace_bytes (declarations l) (global_id l) (local_id l) (origin l) width
    (fun i => proj2 (width_bounds i))) as H. fold (body l) (count l) in H.
  unfold small, row_bytes, postfix, classifier; destruct (domain l) as [a|];
    rewrite !Wire.size_app; cbn [Wire.size fold_right]; rewrite ?Wire.size_app, ?formation_size; lia.
Qed.

Definition suffix ls := flat_map row_bytes ls.
Definition instructions ls := fold_right Nat.add 0 (map count ls).
Lemma suffix_bound L ls : Forall (small L) ls ->
  size (suffix ls) <= 17*instructions ls + (4*L+3)*length ls.
Proof.
  induction 1 as [|l ls H T IH]; [cbn; lia|].
  pose proof (proj1 (line_bound _ _ H)).
  unfold suffix, instructions in *; cbn [flat_map map fold_right length]; rewrite Wire.size_app; nia.
Qed.

(** The public model is a complete certificate with a header and entry count.
    Appending rows replaces that count and retains every byte of its entries. *)
Theorem file_bounds L ls prefix prefix_entries : Forall (small L) ls ->
  36 + width (prefix_entries + length ls) + size prefix + size (suffix ls) <=
    (36 + width prefix_entries + size prefix) + 15 + 17*instructions ls + (4*L+3)*length ls /\
  forall l, In l ls -> size (classifier l) <= 2*L+1.
Proof.
  intros all; split.
  - pose proof (suffix_bound _ _ all); pose proof (width_bounds prefix_entries).
    pose proof (width_bounds (prefix_entries+length ls)); lia.
  - intros l member. exact (proj2 (line_bound L l (proj1 (Forall_forall _ _) all l member))).
Qed.
End Bound.

Print Assumptions file_bounds.
