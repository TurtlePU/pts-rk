From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactViews CompactMachine CompactScope ParallelJudgments.
From PTSrk.ExplicitPTS.research Require RadixFileDemands RadixCompactRowMeaning.
Import ListNotations.
Set Implicit Arguments.
Definition matches ts f rr (d:bool*option RadixCompactRowMeaning.key)(j:RadixFileDemands.job):Prop:=
 match snd d,j with
 |None,RadixFileDemands.Guarded b=>b=fst d
 |Some(b,a,t),RadixFileDemands.Applied i h key cl=>nth_error ts i=Some(AdaptiveMarker.mark 0 b) /\
 nth_error ts h=Some(AdaptiveMarker.embed t) /\key=RadixClassGroups.name f rr(AdaptiveMarker.embed a) /\(cl=true<->closed 0 a)
 |_,_=>False end.
Lemma guard ts f rr b j:matches ts f rr(b,None)j<->j=RadixFileDemands.Guarded b.
Proof. destruct j;cbn [matches fst snd];split;intro E;try contradiction;try discriminate;congruence. Qed.
Lemma row ts f rr r j:matches ts f rr(RadixCompactRowMeaning.observation r)j<->RadixFileDemands.issued ts f rr r j.
Proof. destruct r as[q|q o t|d e|v];try apply guard.
 destruct q as[a [[u|k u|u v]|]|z],o;try apply guard.
 - destruct j;reflexivity.
 - unfold RadixCompactRowMeaning.observation,RadixCompactRowMeaning.readback,RadixCompactRowMeaning.type_mark,materialize;
   destruct(rank_value z);apply guard. Qed.
Lemma aligned {X:Type}(facts:X->bool*option RadixCompactRowMeaning.key)ts f rr xs rs jobs:
 map facts xs=map RadixCompactRowMeaning.observation rs->Forall2(fun x j=>matches ts f rr(facts x)j)xs jobs->
 Forall2(RadixFileDemands.issued ts f rr)rs jobs.
Proof. intros Eq Rel;revert rs Eq;induction Rel as[|a b xs js H T IH];intros[|r rs]E;cbn in E;try discriminate;[constructor|].
 injection E as Head Tail;constructor;[apply row;now rewrite <-Head|now apply IH]. Qed.
Lemma reverse_issued {A B:Type}(F:A->B->Prop)xs ys:Forall2 F xs ys->Forall2 F(rev xs)(rev ys).
Proof. induction 1;[constructor|cbn[rev];apply Forall2_app;[assumption|constructor;[assumption|constructor]]]. Qed.
Print Assumptions aligned.
