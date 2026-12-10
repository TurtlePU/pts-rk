From Stdlib Require Import Lists.List NArith.NArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Emit Checked File Numbering Program Statement Calibration Tables Conversion Words.
From PTSrk.MM0Compiler.NativeBinary Require FromTyping.
From PTSrk.MM0Compiler.Forward Require Search.
From BinaryTest Require ForwardChecks.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax.

Definition universe n := Ground.Certificate (selected_rules all_axioms)
  (aH (EU (quote_nat n)) (EU EZ)) [Ground.Call 49 [quote_nat n] []] 0.

(** Dead calls before and after the selected root, a shared premise, and a
    reachable order which differs from the original numbering. *)
Definition shared :=
  let m := EU (ES EZ) in let a := EU EZ in
  Ground.Certificate (selected_rules all_axioms) (aH m a)
    [Ground.Call 0 [EZ] []; Ground.Call 20 [m] []; Ground.Call 49 [ES EZ] [];
     Ground.Call 21 [m;m;m] [1;1]; Ground.Call 53 [m;m;a] [2;3];
     Ground.Call 0 [EZ] []] 4.

Definition fixture i := match i with
  | 5 => shared | 6 => universe 0 | 7 => universe 31 | _ => ForwardChecks.sample i end.
Definition export_fixture i := Emit.compile (fixture i).
Definition exact_fixture i := Emit.export (fixture i).
Definition inspect_bytes := Checked.inspect.
Definition check_bytes := Checked.read.
Definition read_ops := Program.read.
Definition make_file := File.write.
Definition read_ground := Ground.read.

Example shared_order :
  option_map fst (export_fixture 5) = Some [2;1;3;4] /\ exact_fixture 5 = None.
Proof. vm_compute; auto. Qed.

Example short_conversion_refused : Emit.script_for (fun _ _ => 0) (fixture 4) = None.
Proof. vm_compute; reflexivity. Qed.

Definition pointer_body (fresh : bool) : list Program.instruction :=
  [(17,0);(if fresh then (16,0) else (18,0));(16,2);(18,0);(16,2);(16,35);(20,49)]%N.
Definition pointer_file fresh := File.write (𝓤 0) (𝓤 0) (pointer_body fresh).
Example literal_pointer_test :
  option_map (Checked.read None) (pointer_file false) = Some (Some (𝓤 0,𝓤 0)) /\
  option_map (Checked.read None) (pointer_file true) = Some None.
Proof. vm_compute; auto. Qed.

Print Assumptions shared_order.
Print Assumptions short_conversion_refused.
Print Assumptions literal_pointer_test.

Local Open Scope N_scope.

Example operand_widths :
  Words.next [18] = Some (18,0,[]) /\ Words.next [82;255] = Some (18,255,[]) /\
  Words.next [146;0;1] = Some (18,256,[]) /\
  Words.next [210;255;255;255;255] = Some (18,4294967295,[]) /\
  Words.next [210;0;0;1] = None.
Proof. vm_compute; auto 6. Qed.
Print Assumptions operand_widths.

Definition from_original : forall (m a : Term nat 0), @typ nat RankSorts 0 ε m a ->
  sigT (fun p : Ground.certificate => {s : Emit.script |
    Ground.read (Some (Search.at_judgment m a)) p = Some (m,a) /\
    Emit.script_for Emit.bound p = Some s}) := FromTyping.instructions.

Print Assumptions from_original.
Print Assumptions FromTyping.layout.
Print Assumptions Emit.compiled.
Print Assumptions Checked.sound.

(** Independent byte-boundary ascription. Only opcode representability and
    file size enter as extra hypotheses on the native producer. *)
Theorem bounded_file m a (typing:@typ nat RankSorts 0 ε m a) :
  let proposal := FromTyping.instructions m a typing in
  let ops := rev (Emit.reversed (proj1_sig (projT2 proposal))) in
  forallb Program.valid ops=true ->
  (File.size (Statement.write m a) (Program.write ops)<=File.limit)%N ->
  exists file ids q,
    Emit.compile (projT1 proposal)=Some(ids,file) /\
    File.read file=Some((m,a),ops) /\ Checked.inspect file=Some q /\
    Checked.read (Some (aH (quote_term m) (quote_term a))) file=Some(m,a) /\
    NoDup ids /\ nth_error ids (Ground.root q)=Some (Ground.root (projT1 proposal)) /\
    forall i c, nth_error (Ground.calls q) i=Some c ->
      exists j old, nth_error ids i=Some j /\ nth_error (Ground.calls (projT1 proposal)) j=Some old /\
        Numbering.original_call ids c=Some old.
Proof. intros proposal ops valid size; destruct (FromTyping.certified m a typing valid size)
  as [f [ids [q H]]]; now exists f,ids,q. Qed.
Print Assumptions bounded_file.

From PTSrk.MM0Compiler.Binary Require NativeWire.
From PTSrk.MM0Compiler.NativeBinary Require RoundTrip.

(** The same MMB is the output of the original producer and the input to
    the byte reader. Independent native decoding retains both annotations. *)
Definition native_round_trip m a (d:@typ nat RankSorts 0 ε m a) :
  let ops:=FromTyping.code m a d in forallb Program.valid ops=true ->
  File.size (Statement.write m a) (Program.write ops)<=File.limit ->
  { file | exists order,
    Emit.compile (projT1 (FromTyping.instructions m a d))=Some(order,file) /\
    RoundTrip.read None file=Some (NativeWire.pair m a) /\
    RoundTrip.read (Some (aH (quote_term m) (quote_term a))) file=Some (NativeWire.pair m a) /\
    NativeWire.decode (NativeWire.pair m a)=Some(m,a) } := RoundTrip.exact m a d.

Example rank_boundaries :
  NativeWire.pair (𝓤 255%nat) (𝓤 256%nat) = [0;255;0;0;1;1;0].
Proof. vm_compute; reflexivity. Qed.

Example broken_scope :
  NativeWire.decode [3;0;0;1;1;0;0;0;0;0] = None /\
  NativeWire.decode [0;0;0;0;0] = None /\ NativeWire.decode [0;255] = None.
Proof. vm_compute; auto. Qed.
Print Assumptions native_round_trip.
Print Assumptions rank_boundaries.
Print Assumptions broken_scope.
Print Assumptions RoundTrip.read_typed.
