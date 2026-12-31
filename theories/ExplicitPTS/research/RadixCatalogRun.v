From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetBits RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixLevelGather RadixPaddedGather
 RadixCatalogCost RadixCatalog RadixLevelNames RadixStoredLevel RadixLevelRun.
From PTSrk.ExplicitPTS.research Require RadixLevelHost RadixLevelDriver RadixGatherNames RadixRankBits
 RadixRankPorts RadixScatterNext RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation coord := RadixScatterNextInputs.field_for_words.
Local Abbreviation parents := RadixScatterNextInputs.parents.
Local Abbreviation home := RadixScatterNextInputs.home_width.
Definition size_bound q:=2+7*q.
Definition width_bound b q:=(b+25)*NetBits.exponent q.
Definition schedule ts q j k:=map(fun i=>RadixStoredLevel.batch ts i(coord q))(seq j k).
Definition view q ts i := map(saved_name(coord q))(old_catalog ts i).
Definition banks := RadixRankBits.bank (list bool).
Definition names := @RadixRankBits.result (list bool).
Definition layout aw f k l(t:banks):=RadixScatterNext.address_width t aw /\ RadixRankBits.width t f /\
 RadixRankPorts.leaves t<=k /\ RadixRankPorts.height t<=3*l+1.
Lemma budgets b q ts j:0<b->operands_size ts<=q ->
 let k:=size_bound q in let l:=width_bound b q in let f:=field_bits b q in
 let a:=aw(coord q) in let stage:=RadixStoredLevel.batch ts j(coord q) in
 a<=l /\ f<=l /\ RadixLevelDriver.good a f stage /\ bounded k l stage.
Proof.
 intros B M k l f a stage.
 destruct(RadixScatterNextInputs.directories ts j (coord q))as [Bound [Cap _]].
 assert(K:length(parents ts j)<=k)by(unfold k,size_bound;lia).
 assert(F:length(parents ts j)<=2^f)by(eapply Nat.le_trans;[exact K|apply field_capacity;exact B]).
 destruct(@prepared ts j (coord q) f F)as [Good [Count Height]].
 set(e:=NetBits.exponent q). pose proof(NetBits.exponent_pos q)as E;pose proof(NetBits.ex_bound q)as [_ Q];fold e in Q,E.
 assert(H:home ts j<=4+e).
 { unfold home;apply Nat.log2_up_le_pow2;[lia|];rewrite Nat.pow_add_r;change(2^4)with 16;lia. }
 assert(A:a<=l)by(unfold a,aw,coord,l,width_bound;fold e;nia).
 assert(V:f<=l)by(unfold f,field_bits,l,width_bound;apply Nat.mul_le_mono_r;lia).
 assert(Hb:home ts j<=l)by(unfold l,width_bound;fold e;nia).
 split;[exact A|];split;[exact V|];split;[exact Good|].
 unfold bounded,stage,RadixStoredLevel.batch;cbn [RadixLevelDriver.home RadixLevelDriver.requests RadixLevelDriver.queries].
 rewrite RadixGatherNames.slot_count;split;[exact Hb|split;[exact K|split]].
 - eapply Nat.le_trans;[apply Nat.eq_le_incl;exact Count|apply Nat.mul_le_mono_l,K].
 - eapply Nat.le_trans;[exact Height|lia].
Qed.
Section Catalog.
Context {A:Set} (b q:nat) (ts:list ClosedTarget.tree).
Let f:=field_bits b q.
Let a:=aw(coord q).
Let k:=size_bound q.
Let l:=width_bound b q.
Hypothesis multiplier:0<b.
Hypothesis fit:operands_size ts<=q.
(** Each archive entry is observed at the level where the physical loop
    created it. The numbering also fixes the payload of the final bank. *)
Theorem levels steps:forall j (t:banks) acc (o:term RadixLevelHost.symbol A),
 names t=view q ts j -> RadixScatterNext.address_width t a -> RadixRankBits.width t f ->
 RadixRankPorts.leaves t<=k -> RadixRankPorts.height t<=3*l+1 ->
 exists final hs d v,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table
 (RadixLevelDriver.start a f t(schedule ts q j steps)acc o) d v (RadixLevelDriver.exit_ final(stack hs acc)o) /\
 map names hs=map(view q ts)(seq j steps) /\ names final=view q ts (j+steps) /\
 RadixScatterNext.address_width final a /\ RadixRankBits.width final f /\
 layout a f k l final /\ Forall(layout a f k l)hs /\
 d<=2+steps*(1000*(l+2)^2) /\ v<=2+steps*(1000*(k+1)*(l+2)).
Proof.
 induction steps as [|steps IH];intros j t acc o Names Addr Width K H.
 - exists t,[],2,2;rewrite Nat.add_0_r;split;[apply RadixLevelDriver.stopping|].
   split;[reflexivity|];split;[exact Names|];split;[exact Addr|];split;[exact Width|];split;[repeat split;assumption|split;[constructor|cbn;lia]].
 - set(stage:=RadixStoredLevel.batch ts j(coord q));set(tail:=schedule ts q(S j)steps).
   destruct(@budgets b q ts j multiplier fit)as [Aw [Fw [Good Bounded]]].
   destruct(@RadixLevelDriver.one_level a f A t stage tail acc o Good Addr Width)as
    (u & d & v & Go & Stored & AU & WU & KU & HU & D & V).
   assert(Next:names u=view q ts(S j)).
   { etransitivity;[exact Stored|]. apply (@RadixStoredLevel.next ts j (coord q) f t);
     [exact Names|apply consistent_catalog|apply RadixScatterNextInputs.coordinate_fits,fit|exact Addr|exact Width]. }
   destruct(@allowance a f k l t stage Aw Fw Bounded K H)as [R W].
   change (bounded k l stage) in Bounded;change(f<=l) in Fw;destruct Bounded as [HB [KB _]].
   destruct(IH (S j) u (RadixLevelDriver.keep t acc) o Next AU WU
     (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ KU) KB) ltac:(eapply Nat.le_trans;[exact HU|lia]))
   as (last & hs & e & z & Finish & Hist & Last & AL & WL & Full & All & E & Z).
   exists last,(t::hs),(d+e),(v+z);split;[eapply RAMPortTrace.link;[exact Go|exact Finish]|].
   split;[cbn [map seq];apply f_equal2;assumption|];split.
   + replace (j+S steps)with(S j+steps)by lia;exact Last.
   + split;[exact AL|];split;[exact WL|];split;[exact Full|];split;[constructor;[repeat split;assumption|exact All]|].
     cbn [Nat.mul];split;lia.
Qed.
End Catalog.
Print Assumptions levels.
