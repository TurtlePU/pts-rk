From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Forward Require Search Total.
From PTSrk.MM0Compiler.Binary Require Emit Production.

Lemma unpin pin p m a : Ground.read pin p = Some (m,a) -> Ground.read None p = Some (m,a).
Proof.
  unfold Ground.read; destruct (List.list_eq_dec _ _ _); [|discriminate].
  destruct (Ground.replay _ _); [|discriminate]. destruct (Ground.atom_eq _ _); [|discriminate].
  destruct (Ground.requested pin _); [trivial|discriminate].
Qed.

(** The script is computational data. The closed typing supplies the complete
    trace and the termination proof, with no external fuel or MM1 assembler. *)
Definition instructions m a (d : @typ nat RankSorts 0 ε m a) :
  sigT (fun p : Ground.certificate =>
    { s : Emit.script | Ground.read (Some (Search.at_judgment m a)) p = Some (m,a) /\
                       Emit.script_for Emit.bound p = Some s }).
Proof.
  destruct (Total.producer m a d) as [p P]. exists p.
  destruct (Emit.script_for Emit.bound p) as [s|] eqn:E.
  - exists s; auto.
  - exfalso; destruct (Production.script_total _ _ _ (unpin _ _ _ _ P)) as [s H].
    congruence.
Defined.

Print Assumptions instructions.

From Stdlib Require Import Lists.List NArith.NArith.
From PTSrk.MM0Compiler.Binary Require File Program Statement.

Definition code m a d := rev (Emit.reversed (proj1_sig (projT2 (instructions m a d)))).

Theorem layout m a d :
  forallb Program.valid (code m a d) = true ->
  (File.size (Statement.write m a) (Program.write (code m a d)) <= File.limit)%N ->
  { file | File.write m a (code m a d) = Some file /\ File.read file = Some ((m,a),code m a d) }.
Proof.
  intros ops size. destruct (File.write _ _ _) as [file|] eqn:E.
  - exists file; split; [reflexivity|exact (File.read_written _ _ _ _ E)].
  - exfalso; destruct (proj2 (File.representable m a _) (conj ops size)) as [f H]; congruence.
Defined.

Print Assumptions layout.

From PTSrk.MM0Compiler.Binary Require Replay Checked Numbering.

(** Every closed native typing with representable code exports a file. The
    pin is checked on the actual public statement and on the replayed root. *)
Definition certified m a (d : @typ nat RankSorts 0 ε m a) :
  let p:=projT1 (instructions m a d) in
  forallb Program.valid (code m a d)=true ->
  (File.size (Statement.write m a) (Program.write (code m a d)) <= File.limit)%N ->
  { file | exists order q,
    Emit.compile p=Some(order,file) /\ File.read file=Some((m,a),code m a d) /\
    Checked.inspect file=Some q /\ Checked.read (Some (Search.at_judgment m a)) file=Some(m,a) /\
    NoDup order /\ nth_error order (Ground.root q)=Some(Ground.root p) /\
    forall i c, nth_error (Ground.calls q) i=Some c ->
      exists j original, nth_error order i=Some j /\ nth_error (Ground.calls p) j=Some original /\
        Numbering.original_call order c=Some original }.
Proof.
  intros p ops size. destruct (layout m a d ops size) as [file [W F]].
  exists file. unfold p,code in *; destruct (instructions m a d) as [src [s [H S]]]; cbn in *.
  pose proof (Replay.compile_written _ _ _ _ _ (unpin _ _ _ _ H) S W) as E.
  destruct (Emit.compiled _ _ _ E) as [x [y [q [G [R [I [D [Root Rows]]]]]]]].
  exists (Replay.numbering s),q; repeat split; auto.
  unfold Checked.read; rewrite I; apply Replay.pinned; unfold Checked.read in R; rewrite I in R.
  rewrite (unpin _ _ _ _ H) in G; now injection G as <- <-.
Defined.
Print Assumptions certified.
