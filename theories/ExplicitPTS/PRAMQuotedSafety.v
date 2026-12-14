From Stdlib Require Import List Bool.
From PTSrk.ExplicitPTS Require Import PRAMQuotedVerifier PRAMWireGrade RAMStencilGrade.
Import ListNotations.
Theorem named_template tree:let q:=PRAMQuotedVerifier.program tree in
 linear q=true /\ concrete q=true /\ graded [false;true] q=true.
Proof. destruct tree;vm_compute;repeat split;reflexivity. Qed.
