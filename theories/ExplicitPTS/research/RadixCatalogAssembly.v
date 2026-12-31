From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import NetBits Serial RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixLevelGather RadixCatalogCost RadixCatalog
 RadixCatalogRun RadixCatalogSeed RadixCatalogDescriptors.
From PTSrk.ExplicitPTS.research Require RadixLoadRules RadixLevelHost RadixLevelDriver RadixLevelRun RadixFront
 RadixCatalogLoad RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation coord:=RadixScatterNextInputs.field_for_words.
Definition layers ts q:=rev(map(fun j=>layer ts j(coord q))(seq 0 (RadixCatalog.exponent ts))).
Definition start {A:Set} b q ts acc(o:term RadixLevelHost.symbol A):=
 let f:=field_bits b q in let c:=coord q in RadixCatalogLoad.go(aw c)f(layers ts q)[]
 (RadixCatalogLoad.launch f c(tokens ts f)acc o).
Lemma assembled_schedule q ts:rev(map RadixCatalogLoad.batch_of(layers ts q))++[]=schedule ts q 0(RadixCatalog.exponent ts).
Proof. unfold layers,schedule;rewrite map_rev,rev_involutive,app_nil_r,map_map.
 apply map_ext;intro i;apply instruction_agrees.
Qed.
Lemma accumulated {A} (cost:A->nat) xs n :Forall(fun x=>cost x<=n)xs->
 fold_right(fun x k=>cost x+k)0 xs<=length xs*n.
Proof. induction 1;cbn [length fold_right Nat.mul];lia. Qed.
Lemma scalar_rounds h aw H L:h<=L->aw<=L->H<=L->
 2+(3*H+1+1+(1+h*(6*H+5))+(4*H+h+4*aw+7)+2)<=30*(L+2)^2.
Proof. intros;assert(G:h*(6*H+5)<=L*(6*L+5))by(apply Nat.mul_le_mono;lia);rewrite Nat.pow_2_r;nia. Qed.
Lemma scalar_work h aw K B L:h<=L->aw<=L->K<=B->
 2+(4*K+1+(1+h*(8*K+3))+(h+4*aw+11)*K+2)<=40*(B+1)*(L+2).
Proof. intros;assert(X:h*(8*K+3)<=L*(8*B+3))by(apply Nat.mul_le_mono;lia);
 assert(Y:(h+4*aw+11)*K<=(5*L+11)*B)by(apply Nat.mul_le_mono;lia);nia. Qed.
Lemma layer_cost b q ts j:0<b->operands_size ts<=q->let l:=width_bound b q in let k:=size_bound q in
 let a:=aw(coord q) in let i:=layer ts j(coord q) in
 RadixCatalogLoad.rounds i a<=30*(l+2)^2 /\ RadixCatalogLoad.work i a<=40*(k+1)*(l+2).
Proof.
 intros B M l k a i;destruct(@budgets b q ts j B M)as [Aw [_ [_ [H [K _]]]]].
 change(RadixScatterNextInputs.home_width ts j<=l)in H.
 destruct(descriptor_bank ts j (coord q))as [E [Pack [Ht Len]]].
 destruct(RadixScatterNextInputs.directories ts j(coord q))as [Bound _].
 assert(N:leaves(tree ts j(coord q))<=k).
 { rewrite <-seq_length,Len;eapply Nat.le_trans;[exact Bound|unfold k,size_bound;lia]. }
 unfold RadixCatalogLoad.rounds,RadixCatalogLoad.work,i,layer;cbn [RadixCatalogLoad.h RadixCatalogLoad.descriptors].
 split;[apply scalar_rounds;[exact H|exact Aw|exact(Nat.le_trans _ _ _ Ht H)]|apply scalar_work;assumption].
Qed.
Definition preparation b:=3+30*(b+27)^2+40*10*(b+27).
Lemma preparation_rates b q ts d w:0<b->operands_size ts<=q->
 let a:=aw(coord q) in let items:=layers ts q in let m:=NetBits.exponent q in
 d<=3+RadixCatalogLoad.sum(fun i=>RadixCatalogLoad.rounds i a)items ->
 w<=3+RadixCatalogLoad.sum(fun i=>RadixCatalogLoad.work i a)items ->
 d<=preparation b*m^3 /\ w<=preparation b*(q+1)*m^2.
Proof.
 intros B M a items m D W;set(l:=width_bound b q);set(k:=size_bound q);set(p:=b+27).
 assert(N:length items<=m)by(unfold items,layers;rewrite length_rev,length_map,length_seq;
 unfold m,RadixCatalog.exponent,NetBits.exponent;apply Nat.log2_up_le_mono;lia).
 assert(R:RadixCatalogLoad.sum(fun i=>RadixCatalogLoad.rounds i a)items<=length items*(30*(l+2)^2)).
 { apply accumulated;unfold items,layers;apply Forall_rev;rewrite Forall_map;apply Forall_forall;intros j _;
   exact(proj1(@layer_cost b q ts j B M)). }
 assert(Y:RadixCatalogLoad.sum(fun i=>RadixCatalogLoad.work i a)items<=length items*(40*(k+1)*(l+2))).
 { apply accumulated;unfold items,layers;apply Forall_rev;rewrite Forall_map;apply Forall_forall;intros j _;
   exact(proj2(@layer_cost b q ts j B M)). }
 assert(E:0<m)by apply NetBits.exponent_pos.
 assert(L:l+2<=p*m)by(unfold l,p,width_bound;fold m;nia).
 assert(K:k+1<=10*(q+1))by(unfold k,size_bound;lia).
 assert(X:length items*(30*(l+2)^2)<=m*(30*(p*m)^2))by(apply Nat.mul_le_mono;[exact N|apply Nat.mul_le_mono_l,Nat.pow_le_mono_l,L]).
 assert(Z:length items*(40*(k+1)*(l+2))<=m*(40*(10*(q+1))*(p*m)))by(apply Nat.mul_le_mono;[exact N|apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l,K|exact L]]).
 rewrite round_polynomial in X;rewrite work_polynomial in Z.
 split.
 - assert(P:0<m^3)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
   transitivity((3+30*p^2)*m^3);[rewrite Nat.mul_add_distr_r;lia|apply Nat.mul_le_mono_r;unfold preparation;fold p;lia].
 - rewrite <-Nat.mul_assoc;assert(P:0<(q+1)*m^2)by(apply Nat.mul_pos_pos;[lia|apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia]).
   transitivity((3+40*10*p)*((q+1)*m^2));[rewrite Nat.mul_add_distr_r;lia|apply Nat.mul_le_mono_r;unfold preparation;fold p;lia].
Qed.
Theorem names_from_descriptors {A:Set} b:0<b->exists C,forall q ts acc(o:term RadixLevelHost.symbol A),
 operands_size ts<=q->Forall(fun x=>x<2^field_bits b q)(catalog_bank ts)->
 let n:=Serial.bits b q in let j:=RadixCatalog.exponent ts in let f:=field_bits b q in let a:=aw(coord q) in
 exists last hs d w,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table(start b q ts acc o)d w
 (RadixLevelDriver.exit_ last(RadixLevelRun.stack hs acc)o) /\
 map names hs=map(view q ts)(seq 0 j) /\ names last=view q ts j /\
 layout a f(size_bound q)(width_bound b q)last /\ Forall(layout a f(size_bound q)(width_bound b q))hs /\
 d<=C*(n+1) /\ w<=C*(n+1)*Nat.log2_up(n+2).
Proof.
 intro B;destruct(@RadixFront.front_budget b (preparation b) 3 B)as [D Budget].
 destruct(@catalog A b B)as [E Cat];exists (D+E).
 intros q ts acc o M Tokens n j f a;set(c:=coord q).
 assert(V:Forall(RadixCatalogLoad.valid a f)(layers ts q)).
 { unfold layers;apply Forall_rev;rewrite Forall_map;apply Forall_forall;intros;apply descriptor_good;assumption. }
 destruct(@RadixCatalogLoad.load A a f f c(tokens ts f)(layers ts q)V [] acc o)as [d [v [Go [RD WV]]]].
 rewrite assembled_schedule in Go.
 destruct(Cat q ts acc o M Tokens)as (last & hs & e & z & End & Hist & Last & WW & AW & Full & All & R & Y).
 exists last,hs,(d+e),(v+z);split;[eapply RAMPortTrace.link;[exact Go|exact End]|].
 split;[exact Hist|];split;[exact Last|];split;[exact Full|];split;[exact All|].
 destruct(@preparation_rates b q ts d v B M RD WV)as [RR YY].
 destruct(Budget q 0 d v(Nat.le_0_l _)RR YY)as [DD VV];change(d<=D*(n+1))in DD;
 change(v<=D*(n+1)*Nat.log2_up(n+2))in VV. split;rewrite !Nat.mul_add_distr_r;apply Nat.add_le_mono;assumption.
Qed.
Print Assumptions names_from_descriptors.
