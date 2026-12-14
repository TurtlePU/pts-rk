(** The stopped split-factor site at its prescribed capacity. *)
From Stdlib Require Import Lia.
From AppendixA Require FiniteCodes.
From HierarchyTest Require Readback.
From RankCountermodel Require Import Split Geometry Failure.
From RankCountermodel Require Levels Cofinal.

Definition sample k := canonical (FiniteCodes.tower (Cofinal.code k)).
Theorem at_split k :
 let N:=Cofinal.code k in let h:=canonical(Readback.rank N) in let z:=canonical 0 in
 admitted N (sample k) ghost h /\ admitted N (sample k) z z /\
 member N z z h h /\ (forall x u,~member N x u ghost h).
Proof.
 apply at_capacity.
 - exact (Levels.project (Cofinal.code k)).
 - intros v i. apply (Levels.realize (Cofinal.code k) v i).
   + pose proof (Cofinal.past k);lia.
   + intro j;apply (proj1(Cofinal.power_gap k j)).
 - reflexivity.
Qed.
Print Assumptions at_split.
