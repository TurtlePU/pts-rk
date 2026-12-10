From Stdlib Require Import Lists.List NArith.NArith micromega.Lia.
From PTSrk.MM0Compiler.Binary Require Import Words.
From PTSrk.MM0Compiler.Binary Require Fixed Program Statement.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope bool_scope.

Fixpoint strip (prefix input : bytes) : option bytes :=
  match prefix, input with
  | [], _ => Some input
  | a :: xs, b :: ys => if a =? b then strip xs ys else None
  | _, _ => None end.

Lemma strip_app xs ys : strip xs (xs ++ ys) = Some ys.
Proof. induction xs; cbn; now rewrite ?N.eqb_refl. Qed.

Fixpoint take (n : nat) (input : bytes) : option (bytes * bytes) :=
  match n, input with
  | O, _ => Some ([],input)
  | S k, b :: xs => match take k xs with
      | Some (part,rest) => Some (b::part,rest) | None => None end
  | _, _ => None end.

Lemma take_app xs ys : take (length xs) (xs ++ ys) = Some (xs,ys).
Proof. induction xs; cbn; now rewrite ?IHxs. Qed.

Definition start := 5280.
Definition offset (u : bytes) := start + N.of_nat (length u).
Definition span (body : bytes) := 5 + N.of_nat (length body).
Definition trailer : bytes := [0;0;0;0;0].
Definition limit := 1048576.

Definition frame (u body : bytes) :=
  Fixed.header ++ digits 4 (offset u) ++ Fixed.tables ++ u ++
  Fixed.declarations ++ [198] ++ digits 4 (span body) ++ body ++ trailer.

Lemma fixed_lengths :
  length Fixed.header = 24%nat /\ length Fixed.tables = 5252%nat /\
  length Fixed.declarations = 1873%nat.
Proof. vm_compute; auto. Qed.

Definition size (u body : bytes) := 7163 + N.of_nat (length u) + N.of_nat (length body).

Lemma frame_size u body : N.of_nat (length (frame u body)) = size u body.
Proof.
  destruct fixed_lengths as [H [T D]]. unfold frame, size, trailer.
  rewrite !length_app, !digits_length, H,T,D. cbn [length].
  repeat rewrite Nat2N.inj_add.
  set (u_len := N.of_nat (length u)); set (b_len := N.of_nat (length body)).
  change (24 + (4 + (5252 + (u_len + (1873 + (1 + (4 + (b_len + 5))))))) = 7163 + u_len + b_len).
  lia.
Qed.

(** 0xc6 uses the four-byte theorem span. It includes the command itself.
    The public unifier starts at the offset recorded in fixed table entry 55. *)
Definition sections (input : bytes) : option (bytes * bytes) :=
  let go := fun input =>
    match strip Fixed.header input with
    | Some rest => match number 4 rest with
      | Some (addr,rest) => match strip Fixed.tables rest with
        | Some rest => if (addr <? start) || (limit <? addr) then None else
          match take (N.to_nat (addr-start)) rest with
          | Some (u,rest) => match strip Fixed.declarations rest with
            | Some (198 :: rest) => match number 4 rest with
              | Some (sz,rest) => if (sz <? 5) || (limit <? sz) then None else
                match take (N.to_nat (sz-5)) rest with
                | Some (body,[0;0;0;0;0]) => Some (u,body)
                | _ => None end
              | None => None end
            | _ => None end
          | None => None end
        | None => None end
      | None => None end
    | None => None end in
  if N.of_nat (length input) <=? limit then go input else None.

Lemma sections_frame u body : offset u < 4294967296 -> span body < 4294967296 ->
  N.of_nat (length (frame u body)) <= limit ->
  sections (frame u body) = Some (u,body).
Proof.
  intros Hu Hb Hlen; unfold sections. rewrite (proj2 (N.leb_le _ _) Hlen).
  rewrite frame_size in Hlen. unfold size in Hlen.
  unfold frame. rewrite strip_app, number_digits by exact Hu.
  rewrite strip_app. unfold offset. rewrite (proj2 (N.ltb_ge (start + N.of_nat (length u)) start) ltac:(lia)).
  rewrite (proj2 (N.ltb_ge limit (start + N.of_nat (length u))) ltac:(unfold start; lia)).
  cbn [orb].
  rewrite N.add_comm, N.add_sub, Nat2N.id, take_app, strip_app.
  cbn [app]. rewrite number_digits by exact Hb. unfold span.
  rewrite (proj2 (N.ltb_ge (5 + N.of_nat (length body)) 5) ltac:(lia)),
    (proj2 (N.ltb_ge limit (5 + N.of_nat (length body))) ltac:(lia)).
  cbn [orb]. rewrite N.add_comm, N.add_sub, Nat2N.id, take_app.
  reflexivity.
Qed.

Definition write m a ops : option bytes :=
  let u := Statement.write m a in let body := Program.write ops in
  if forallb Program.valid ops && (size u body <=? limit)
  then Some (frame u body) else None.

Definition read (file : bytes) :=
  match sections file with
  | Some (u,body) => match Statement.read u, Program.read body with
    | Some terms, Some ops => Some (terms,ops)
    | _, _ => None end
  | None => None end.

Theorem read_written m a ops file :
  write m a ops = Some file -> read file = Some ((m,a),ops).
Proof.
  unfold write; destruct (_ && _)%bool eqn:G; [|discriminate].
  apply Bool.andb_true_iff in G as [H L]. apply N.leb_le in L. intros [= <-].
  unfold read; rewrite sections_frame, Statement.read_write, Program.read_write; auto.
  - unfold offset, start, size, limit in *; lia.
  - unfold span, size, limit in *; lia.
  - now rewrite frame_size.
Qed.

Print Assumptions read_written.


Theorem representable m a ops : (exists file, write m a ops = Some file) <->
  forallb Program.valid ops = true /\ size (Statement.write m a) (Program.write ops) <= limit.
Proof.
  unfold write; destruct (_ && _)%bool eqn:G.
  - split; [intros _; apply Bool.andb_true_iff in G as [H L]; split; auto; now apply N.leb_le
           | intros _; eexists; reflexivity].
  - split; [intros [f H]; discriminate|]. intros [H L]; apply N.leb_le in L.
    rewrite H,L in G; discriminate.
Qed.

Print Assumptions representable.
