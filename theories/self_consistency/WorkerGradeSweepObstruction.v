(** Successful untyped substitution at rank two can require three greedy
    sweeps even with a closed normal argument and an open normal body. *)
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadbackWorkers.
Module WorkerGradeSweepObstruction.
Definition body:Term nat 1:=app (app (var fzero) (var fzero)) (var fzero).
Definition argument:Term nat 0:=lam (𝓤 0) (lam (𝓤 0) (app (var (fsucc fzero)) (var fzero))).
Definition start:=subst body argument.
Theorem witness:
  Greedy.normalb body=true /\ Greedy.normalb argument=true /\
  snd (PositiveNormalizationReadbackWorkers.form_workers 2) 0 0 body argument=Some argument /\
  Greedy.normalb (Greedy.rounds 2 start)=false /\ Greedy.rounds 3 start=argument.
Proof. repeat split;reflexivity. Qed.
End WorkerGradeSweepObstruction.
Print Assumptions WorkerGradeSweepObstruction.witness.
