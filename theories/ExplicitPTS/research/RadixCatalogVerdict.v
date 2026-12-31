From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import NetBits Serial RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixCatalogCost RadixCatalog
 RadixCatalogRun RadixCatalogSeed RadixCatalogAssembly RadixCatalogRelease RadixPaddedGather
 RadixLevelGather RadixStoredLevel RadixLevelDriver.
From PTSrk.ExplicitPTS.research Require RadixVerdictRoots RadixVerdictBank RadixVerdictHost RadixLevelHost
 RadixScatterNextInputs RadixStoredRead RadixVerdict RadixGroups RadixFront.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation coord:=RadixScatterNextInputs.field_for_words.
Local Abbreviation pairing:=RadixVerdictRoots.pair.
Local Abbreviation test:=RadixVerdictRoots.extent_test.
Definition home(t:rope pairing):=Nat.log2_up(S(leaves t)).
Definition directory c t:=match RadixVerdictRoots.packed c(home t)(seq_of t)with
 |Some qs=>qs|None=>Leaf ([],[])end.
Definition start {A:Set} b q ts t(o:term RadixLevelHost.symbol A):=
 let f:=field_bits b q in let a:=aw(coord q) in let lens:=rmap(test f)t in
 RadixCatalogAssembly.start b q ts empty (check(directory(coord q)t)(RadixVerdictBank.finish a f(home t)lens o)).
Ltac mono := first [assumption|apply Nat.le_refl|apply Nat.add_le_mono;mono|
 apply Nat.mul_le_mono;mono|apply le_n_S;mono|apply Nat.max_le_compat;mono].
Lemma time_mono a c f h ht lh A C F H T L:a<=A->c<=C->f<=F->h<=H->ht<=T->lh<=L->
 RadixVerdictHost.time a c f h ht lh<=RadixVerdictHost.time A C F H T L.
Proof. intros;unfold RadixVerdictHost.time,RadixVerdictHost.check_rounds;cbn zeta;mono. Qed.
Lemma work_mono a c f h k n j A C F H K N J:a<=A->c<=C->f<=F->h<=H->k<=K->n<=N->j<=J->
 RadixVerdictHost.work a c f h k n j<=RadixVerdictHost.work A C F H K N J.
Proof. intros;unfold RadixVerdictHost.work,RadixVerdictHost.check_work;cbn zeta;mono. Qed.
Lemma final_bound a f k l t qs h lens n:a<=l->f<=l->layout a f k l t ->
 h<=l->height qs<=l+1->height lens<=l->leaves qs<=2*k->leaves lens<=k->n<=k->
 RadixVerdictBank.rounds a f h t qs lens<=500*(l+2)^2 /\
 RadixVerdictBank.work a f h t qs n lens<=500*(k+1)*(l+2).
Proof.
 intros A F [_ [_ [T Ht]]] H HQ HL K L N.
 destruct(shape_raw t qs)as [RawH RawK].
 change(height(RadixScatterNextInputs.raw t qs)=S(Nat.max(RadixRankPorts.height t)(height qs)))in RawH.
 change(leaves(RadixScatterNextInputs.raw t qs)=RadixRankPorts.leaves t+leaves qs)in RawK.
 assert(M:Nat.max (RadixRankPorts.height t)(height qs)<=3*l+1)by lia.
 assert(R:height(RadixScatterNextInputs.raw t qs)<=3*l+2)by(rewrite RawH;lia).
 assert(V:leaves(RadixScatterNextInputs.raw t qs)<=3*k)by(rewrite RawK;lia).
 assert(Max:Nat.max a f<=l)by lia.
 split.
 - unfold RadixVerdictBank.rounds.
   transitivity(3*(3*l+1)+2*l+2*l+8+1+RadixVerdictHost.time l l l l (3*l+2) l+(3*(3*l+1)+l+6)).
   + apply Nat.add_le_mono;[apply Nat.add_le_mono;[mono|apply time_mono;assumption]|mono].
   + unfold RadixVerdictHost.time,RadixVerdictHost.check_rounds;rewrite Nat.max_id,Nat.pow_2_r;clear -l;cbn zeta;nia.
 - unfold RadixVerdictBank.work;transitivity((2*l+2*l+8)*k+(2*l+6)*(2*k)+1+
   RadixVerdictHost.work l l l l(3*k) k k+(l+l+8)*k).
   + apply Nat.add_le_mono;[apply Nat.add_le_mono;[mono|apply work_mono;assumption]|mono].
   + unfold RadixVerdictHost.work,RadixVerdictHost.check_work;clear -k l;cbn zeta;nia.
Qed.
Definition finish_factor p:=(2+12*p+10+500*p^2)+(2+10*10*p+500*10*p).
Lemma ending_rates b q j d w e z:
 let m:=NetBits.exponent q in let l:=width_bound b q in let k:=size_bound q in
 j<=m -> d<=2+j*(3*(3*l+1)+l+6) -> w<=2+j*((l+l+8)*k) ->
 e<=500*(l+2)^2->z<=500*(k+1)*(l+2)->
 d+e<=finish_factor(b+27)*m^2 /\ w+z<=finish_factor(b+27)*(q+1)*m^2.
Proof.
 intros m l k J D W E Z;set(p:=b+27). assert(M:0<m)by apply NetBits.exponent_pos.
 assert(L:l+2<=p*m)by(unfold l,width_bound,p;fold m;nia).
 assert(K:k+1<=10*(q+1))by(unfold k,size_bound;lia).
 assert(P:0<p)by(unfold p;lia).
 assert(A:j*(3*(3*l+1)+l+6)<=m*((12*p+10)*m))by(apply Nat.mul_le_mono;[exact J|nia]).
 assert(B:(l+2)^2<=(p*m)^2)by(apply Nat.pow_le_mono_l,L).
 assert(X:j*((l+l+8)*k)<=m*((10*p*m)*(10*(q+1))))by(apply Nat.mul_le_mono;[exact J|apply Nat.mul_le_mono;nia]).
 assert(Y:(k+1)*(l+2)<=(10*(q+1))*(p*m))by(apply Nat.mul_le_mono;assumption).
 split.
 - transitivity((2+12*p+10+500*p^2)*m^2);[|apply Nat.mul_le_mono_r;unfold finish_factor;lia].
   assert(Scale:(p*m)^2=p^2*m^2)by(rewrite !Nat.pow_2_r;ring).
   rewrite Scale in B;replace(m*((12*p+10)*m))with((12*p+10)*m^2)in A by(rewrite Nat.pow_2_r;ring).
   rewrite !Nat.mul_add_distr_r;assert(0<m^2)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
   rewrite <-Nat.mul_assoc;lia.
 - rewrite <-Nat.mul_assoc;transitivity((2+10*10*p+500*10*p)*((q+1)*m^2));[|apply Nat.mul_le_mono_r;unfold finish_factor;lia].
   replace(m*(10*p*m*(10*(q+1))))with((10*10*p)*((q+1)*m^2))in X by(rewrite Nat.pow_2_r;ring).
   assert(BB:500*(k+1)*(l+2)<=500*10*p*((q+1)*m^2)).
   { rewrite <-Nat.mul_assoc;eapply Nat.le_trans;[apply Nat.mul_le_mono_l,Y|].
     replace(500*(10*(q+1)*(p*m)))with((500*10*p)*((q+1)*m))by ring.
     apply Nat.mul_le_mono_l,Nat.mul_le_mono_l;clear -M;rewrite Nat.pow_2_r;nia. }
   rewrite !Nat.mul_add_distr_r;assert(0<(q+1)*m^2)by(apply Nat.mul_pos_pos;[lia|apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia]);lia.
Qed.
Definition verdict_ports {A:Set} b q (t:rope pairing)(o:term RadixLevelHost.symbol A):=
 let c:=coord q in let f:=field_bits b q in
 check(directory c t)(RadixVerdictBank.finish(aw c)f(home t)(rmap(test f)t)o).
Section Naming.
Context {A:Set}(b:nat)(begin_:nat->list ClosedTarget.tree->term@{Set Set} RadixLevelHost.symbol A->term@{Set Set} RadixLevelHost.symbol A->graph@{Set Set Set Set} RadixLevelHost.symbol A).
Definition names_with I:=forall q ts acc o,operands_size ts<=q->Forall(fun x=>x<2^field_bits b q)(catalog_bank ts)->
 let n:=Serial.bits b q in let j:=RadixCatalog.exponent ts in let f:=field_bits b q in let a:=aw(coord q)in
 exists last hs d w,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table(begin_ q ts acc o)d w
 (RadixLevelDriver.exit_ last(RadixLevelRun.stack hs acc)o) /\
 map names hs=map(view q ts)(seq 0 j) /\ names last=view q ts j /\
 layout a f(size_bound q)(width_bound b q)last /\ Forall(layout a f(size_bound q)(width_bound b q))hs /\
 d<=I*(n+1) /\w<=I*(n+1)*Nat.log2_up(n+2).
Theorem finish:0<b->(exists I,names_with I)->exists C,forall q ts t(o:term RadixLevelHost.symbol A),
 operands_size ts<=q->Forall(fun x=>x<2^field_bits b q)(catalog_bank ts)->
 let f:=field_bits b q in let c:=coord q in let n:=Serial.bits b q in let old:=old_catalog ts(RadixCatalog.exponent ts) in
 Forall(RadixVerdictRoots.fits f c)(seq_of t)->leaves t<=size_bound q->height t<=width_bound b q->
 exists d w,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table(begin_ q ts empty(verdict_ports b q t o))d w
 (RadixVerdictHost.answer(forallb(RadixVerdictRoots.agree old)(seq_of t))o) /\
 d<=C*(n+1) /\ w<=C*(n+1)*Nat.log2_up(n+2).
Proof.
 intros B [I Start].
 destruct(@RadixFront.front_budget b(finish_factor(b+27)) 2 B)as [G Budget];exists(I+G).
 intros q ts t o M Tokens f c n old Fit K Height.
 set(h:=home t);set(a:=aw c);set(l:=width_bound b q);set(k:=size_bound q);set(m:=NetBits.exponent q);set(j:=RadixCatalog.exponent ts).
 set(lens:=rmap(test f)t);set(qs:=directory c t);set(fin:=RadixVerdictBank.finish a f h lens o).
 destruct(Start q ts empty(check qs fin)M Tokens)as (last & hs & d & w & Names & Hist & Last & Full & All & D & W).
 assert(Lim:Forall(fun p:SparseViewNames.site*nat=>site_limit(fst p)<2^c)old).
 { pose proof (@RadixScatterNextInputs.coordinate_fits q ts j M)as X;apply Forall_app in X as [X _];now rewrite Forall_map in X. }
 assert(N:length(seq_of t)<=2^h)by(rewrite seq_length;unfold h,home;pose proof(@home_space _ (seq_of t))as C;rewrite seq_length in C;lia).
 destruct Full as [Addr [Width [LC LH]]].
 destruct(@RadixVerdictRoots.run A f c h old last t o Last (consistent_catalog ts j) Lim Addr Width Fit N)
 as (q0 & e & z & Q & QH & Finish & E & Z).
 assert(Id:qs=q0)by(unfold qs,directory;unfold h in Q;rewrite Q;reflexivity).
 subst q0;fold lens in Finish,E,Z.
 destruct(@release A a f k l hs last qs fin All)as [r [v [Drain [R V]]]].
 exists(d+(r+e)),(w+(v+z));split.
 - eapply RAMPortTrace.link;[exact Names|];eapply RAMPortTrace.link;[exact Drain|exact Finish].
 - assert(Len:length hs=j)by(apply(f_equal (@length _))in Hist;rewrite !length_map,length_seq in Hist;exact Hist).
   assert(J:j<=m)by(unfold j,RadixCatalog.exponent,m,NetBits.exponent;apply Nat.log2_up_le_mono;lia).
   destruct(@budgets b q ts 0 B M)as [A0 [FV _]];fold a c l f in A0,FV. change(a<=l)in A0.
   assert(EM:0<m)by apply NetBits.exponent_pos;pose proof(NetBits.ex_bound q)as [_ PC];fold m in PC.
   assert(H:h<=l).
   { transitivity(4+m);[unfold h,home;apply Nat.log2_up_le_pow2;[lia|];rewrite Nat.pow_add_r;change(2^4)with 16;unfold size_bound in K;lia|
     unfold l,width_bound;fold m;nia]. }
   assert(QK:leaves qs=2*leaves t).
   { unfold RadixVerdictRoots.packed in Q;pose proof(@RadixOccurrenceGroups.pack_rows_contents _ (S h)
       (RadixVerdictRoots.directory c(S h)0(seq_of t)) ltac:(unfold RadixVerdictRoots.directory;rewrite RadixScatterNextInputs.numbered_length,RadixVerdictRoots.sites_count;change(2^S h)with(2*2^h);lia))as QQ.
     rewrite Q in QQ;cbn [opt_contents]in QQ;rewrite <-!seq_length,QQ;unfold RadixVerdictRoots.directory;rewrite RadixScatterNextInputs.numbered_length,RadixVerdictRoots.sites_count;reflexivity. }
   destruct(mapped_shape(test f)t)as [KL HL];fold lens in KL,HL.
   destruct(@final_bound a f k l last qs h lens(length(seq_of t)) A0 FV (conj Addr(conj Width(conj LC LH)))
     H ltac:(lia) ltac:(rewrite HL;exact Height) ltac:(rewrite QK;apply Nat.mul_le_mono_l,K) ltac:(rewrite KL;exact K) ltac:(rewrite seq_length;exact K))
     as [EndD EndW].
   change(r<=2+length hs*(3*(3*l+1)+Nat.max a f+6))in R.
   change(v<=2+length hs*((a+f+8)*k))in V.
   assert(RE:forall i,r<=2+i*(3*(3*l+1)+Nat.max a f+6)->i=j->r<=2+j*(3*(3*l+1)+Nat.max a f+6))by(intros ? X <-;exact X).
   specialize(RE _ R Len).
   assert(VE:forall i,v<=2+i*((a+f+8)*k)->i=j->v<=2+j*((a+f+8)*k))by(intros ? X <-;exact X).
   specialize(VE _ V Len).
   assert(RR:r<=2+j*(3*(3*l+1)+l+6))by(eapply Nat.le_trans;[exact RE|];mono || (apply Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.add_le_mono_l;lia)).
   assert(VV:v<=2+j*((l+l+8)*k))by(eapply Nat.le_trans;[exact VE|];mono).
   destruct(@ending_rates b q j r v e z J RR VV (Nat.le_trans _ _ _ E EndD)(Nat.le_trans _ _ _ Z EndW))as [S0 T0].
   destruct(Budget q 0(r+e)(v+z)(Nat.le_0_l _)S0 T0)as [DG WG];change(r+e<=G*(n+1))in DG;change(v+z<=G*(n+1)*Nat.log2_up(n+2))in WG.
   split;rewrite !Nat.mul_add_distr_r;apply Nat.add_le_mono;assumption.
Qed.
End Naming.
Theorem run {A:Set} b:0<b->exists C,forall q ts t(o:term RadixLevelHost.symbol A),
 operands_size ts<=q->Forall(fun x=>x<2^field_bits b q)(catalog_bank ts)->
 let f:=field_bits b q in let c:=coord q in let n:=Serial.bits b q in let old:=old_catalog ts(RadixCatalog.exponent ts) in
 Forall(RadixVerdictRoots.fits f c)(seq_of t)->leaves t<=size_bound q->height t<=width_bound b q->
 exists d w,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table(start b q ts t o)d w
 (RadixVerdictHost.answer(forallb(RadixVerdictRoots.agree old)(seq_of t))o) /\
 d<=C*(n+1) /\ w<=C*(n+1)*Nat.log2_up(n+2).
Proof. intro B;exact(@finish A b (@RadixCatalogAssembly.start A b) B (@names_from_descriptors A b B)). Qed.
Definition seeded {A:Set} b q ts acc(o:term RadixLevelHost.symbol A):=
 let f:=field_bits b q in let c:=coord q in
 RadixGatherSeedHost.input f c(RadixCatalogSeed.tokens ts f)(RadixLevelDriver.loop
 (RadixLevelDriver.program(aw c)f(schedule ts q 0(RadixCatalog.exponent ts)))acc o).
Theorem programmed {A:Set} b:0<b->exists C,forall q ts t(o:term RadixLevelHost.symbol A),
 operands_size ts<=q->Forall(fun x=>x<2^field_bits b q)(catalog_bank ts)->
 let f:=field_bits b q in let c:=coord q in let n:=Serial.bits b q in let old:=old_catalog ts(RadixCatalog.exponent ts) in
 Forall(RadixVerdictRoots.fits f c)(seq_of t)->leaves t<=size_bound q->height t<=width_bound b q->
 exists d w,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table(seeded b q ts empty(verdict_ports b q t o))d w
 (RadixVerdictHost.answer(forallb(RadixVerdictRoots.agree old)(seq_of t))o) /\
 d<=C*(n+1) /\ w<=C*(n+1)*Nat.log2_up(n+2).
Proof. intro B;apply(@finish A b (@seeded A b) B).
 destruct(@RadixCatalogSeed.catalog A b B)as[I Compute];exists I;intros q ts acc o M Width.
 destruct(Compute q ts acc o M Width)as(last & hs & d & w & Run & Hist & Last & WW & AW & Full & All & D & W).
 exists last,hs,d,w;split;[exact Run|repeat first[assumption|split]]. Qed.
Print Assumptions run.
Print Assumptions programmed.
