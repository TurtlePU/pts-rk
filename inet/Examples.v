From Stdlib Require Import Lists.List.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactMachine.
From PTSrk.ExplicitPTS.research Require Import RadixSerial RadixExamples.
Import ListNotations.

Definition sample_bits f := encoded_bits 2 (raw_words f).
Definition samples := [sample_bits empty_lib; sample_bits empty_lib ++ [false];
    sample_bits (nested J); sample_bits (nested (Pi U (rank 1)))].
Definition answers := map (decide false 2) samples.
Example check_samples : answers = [true; false; true; false].
Proof. vm_compute. reflexivity. Qed.
Set Printing Width 100000.
Set Printing Depth 100000.
Redirect "samples" Eval vm_compute in samples.
