From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.Combinatory Require Import MM0FiniteAxioms.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Pilot Require Forward.
From PTSrk.MM0Compiler.Forward Require Lower Search.
Import MM0FiniteAxioms.

(** Reuse the syntax-directed pilot before fair enumeration. The replay check
    guards this optimization and authenticates the exact requested pair. *)
Fixpoint number (p : Forward.trace) (next : nat) (prior : list Ground.call)
  : nat * list Ground.call :=
  match p with Forward.Apply rule actuals children =>
    let fix sequence ps i commands refs :=
      match ps with
      | nil =>
        (i, Ground.Call (Lower.position Lower.name_eq rule all_axioms) actuals (rev refs) :: commands)
      | child :: more =>
        let '(root, commands') := number child i commands in
        sequence more (S root) commands' (root :: refs)
      end in
    sequence children next prior nil
  end.

Definition checked (M A : Term nat 0) : option (Search.certificate_for M A).
Proof.
  destruct (Forward.export M A) as [tree|]; [|exact None].
  destruct (number tree 0 nil) as [root backwards].
  pose (goal := Search.at_judgment M A).
  destruct (Ground.replay (rev backwards) root) as [found|] eqn:ok; [|exact None].
  destruct (Ground.atom_eq found goal) as [same|]; [|exact None].
  subst found. pose (p := Ground.Certificate (selected_rules all_axioms) goal (rev backwards) root).
  assert (w : Lower.realizes goal) by (exists p; repeat split; exact ok).
  exact (Some (exist _ (proj1_sig w) (Lower.accepts M A w))).
Defined.
