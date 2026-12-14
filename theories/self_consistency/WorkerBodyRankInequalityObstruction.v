(** A variable-consistent numerical rank decoration can still miss the two
    grade equations at beta. The closed example enters a fixed nonnormal
    term in one actual greedy pass, despite a finite initial redex cap. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import StructuralCodes WorkerBodyLabelledDescent.
Module WorkerBodyRankInequalityObstruction.
Import StructuralCodes WorkerBodyLabelledDescent.WorkerBodyLabelledDescent.
Fixpoint erase l:code:=match l with
 |sort r=>Pair (Atom TSort) (encode_nat r)|variable i _=>Pair (Atom TVar) (encode_nat i)
 |product _ a b=>Pair (Atom TPi) (Pair (erase a) (erase b))|abstraction _ _ a b=>Pair (Atom TLam) (Pair (erase a) (erase b))
 |application _ f u=>Pair (Atom TApp) (Pair (erase f) (erase u)) end.
Definition identity {n}:Term nat n:=lam (𝓤 0) (var fzero).
Definition delayed {n}:Term nat n:=lam (𝓤 0) (app (var fzero) (app identity (var fzero))).
Definition delta {n}:Term nat n:=lam (𝓤 0) (app (var fzero) (var fzero)).
Definition source:Term nat 0:=app delayed delayed.
Definition cycle:Term nat 0:=app delta delta.
Definition delayed_stamp h:=abstraction h 1 (sort 0) (application 0 (variable 0 1) (application 0 (abstraction 2 1 (sort 0) (variable 0 1)) (variable 0 1))).
Definition stamp:=application 0 (delayed_stamp 3) (delayed_stamp 2).
Theorem initial:erase stamp=encode_term source /\ ranked (fun _=>0) stamp /\ safe 3 stamp.
Proof. cbn [stamp delayed_stamp safe ranked extend grade lambda];repeat split;intros;first [reflexivity|lia]. Qed.
Lemma fixed k:Greedy.rounds k cycle=cycle.
Proof. induction k;[reflexivity|change (Greedy.rounds k cycle=cycle);exact IHk]. Qed.
Theorem divergent k:Greedy.normalb (Greedy.rounds k source)=false.
Proof. destruct k;[reflexivity|change (Greedy.normalb (Greedy.rounds k cycle)=false);rewrite fixed;reflexivity]. Qed.
End WorkerBodyRankInequalityObstruction.
Print Assumptions WorkerBodyRankInequalityObstruction.initial.
Print Assumptions WorkerBodyRankInequalityObstruction.divergent.
