From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates NetRateAlgebra NetChosenLayout NetFullRun NetVerifier NetSupervisor NetSupervisorRun PRAMSerialRates PRAMSerialVerifier PRAMInteraction.
Import ListNotations.
Definition answers a m c s accepted rounds work:=exists bs,
 budget a m c(outer s)(outer(Halt(stream bs)))rounds work /\(number bs=0 \/ number bs=1) /\(number bs=1<->accepted).
Lemma lift a m c s (yes:Prop) r v:shaped_state s=true->(exists out d w,NetVerifier.path a m c s d w(Halt(stream out)) /\(number out=0 \/ number out=1) /\(number out=1<->yes) /\d<=r /\w<=v)->answers a m c s yes(4*r)(4*v).
Proof. intros Shape [bs [d [w [P [B [A [D W]]]]]]];destruct(realize _ _ _ _ _ _ _ P Shape)as [i [j [Go [I J]]]];exists bs;split;[exists i,j;split;[exact Go|lia]|auto]. Qed.
Theorem verification mode c:2<=c->exists a C d P e,
 (forall ws t,let n:=length ws in let z:=physical_size c n in regular(Nat.log2_up n)t->NetWords.words t=map stream ws++repeat Blank(2^Nat.log2_up n-n)->Forall(fun x:list bool=>length x<=NetBits.width c n)ws->
 answers a mode c(Balanced t)(verdict mode(map number ws))(4*(P*scale z^e))(4*(base mode z*(P*scale z^e)))) /\
 (forall ws,let n:=length ws in Forall(fun x:list bool=>length x<=NetBits.width c n)ws->answers a mode c(words_start ws)(verdict mode(map number ws))(4*(C*(n+1)))(4*(C*word_base mode n*level n^d))) /\
 (forall ws,let n:=length ws in Forall(fun x:list bool=>length x=NetBits.width c n)ws->answers a mode c(bits_start c(concat ws))(verdict mode(map number ws))(4*(C*(length(concat ws)+1)))(4*(C*word_base mode n*level n^d))) /\
 forall input,let B:=length input in answers a mode c(bits_start c input)(encoded mode c input)(4*(C*(B+1)))(4*(C*word_base mode B*level B^d)).
Proof. intro Pos;destruct(verification_by_interaction mode c Pos)as [a [C [d [[P [e Bal]][Words [Group Bits]]]]]];exists a,C,d,P,e;split.
 - intros ws t n z R E W;apply lift;[reflexivity|exact(Bal ws t R E W)].
 - split;[intros ws n W;apply lift;[reflexivity|exact(Words ws W)]|];split;[intros ws n W;apply lift;[reflexivity|exact(Group ws W)]|intros input B;apply lift;[reflexivity|apply Bits]]. Qed.
