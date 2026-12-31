From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetBits Serial RAMPortGraph RAMPortTrace RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOccurrenceGroups RadixCatalogCost RadixCatalog
 RadixOperands RadixPaddedGather RadixLevelGather RadixGroups RadixCatalogRun.
From PTSrk.ExplicitPTS.research Require RadixGatherSeed RadixGatherSeedHost RadixLevelHost RadixLevelDriver
 RadixRankBits RadixRankPorts RadixScatterNext RadixScatterNextInputs RadixLevelRun RadixFront RadixWork.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation coord := RadixScatterNextInputs.field_for_words.
Local Abbreviation seed := RadixGatherSeed.level_zero.
Definition tokens ts f:=RadixOccurrenceGroups.pack_rows (Nat.log2_up(S(length(catalog_bank ts)))) (map(digits f)(catalog_bank ts)).
Lemma token_contents ts f:opt_contents(tokens ts f)=map(digits f)(catalog_bank ts).
Proof. apply pack_rows_contents;rewrite length_map;apply Nat.lt_le_incl,home_space. Qed.
Lemma tokens_width ts f:Forall(fun x:list bool=>length x=f)(opt_contents(tokens ts f)).
Proof. rewrite token_contents,Forall_map;apply Forall_forall;intros;apply digits_length. Qed.
Lemma capacity q ts:operands_size ts<=q->S(length(catalog_bank ts))<=2^coord q.
Proof. intro Fit;rewrite data_length;pose proof(NetBits.ex_bound q)as [_ E].
 eapply Nat.le_trans;[|apply Nat.pow_le_mono_r with (b:=NetBits.exponent q);unfold coord;lia];lia.
Qed.
Lemma token_values ts q f:operands_size ts<=q -> Forall(fun n=>n<2^f)(catalog_bank ts)->
 names(seed(coord q) f(tokens ts f))=view q ts 0.
Proof.
 intros M Fit;pose proof(@RadixGatherSeed.initial_names (coord q) f (tokens ts f)(padded_atlas ts)radix_pair_rank
    ltac:(rewrite token_contents,length_map;now apply capacity)) as E.
 unfold names;etransitivity;[exact E|];rewrite token_contents,map_map.
 assert(Same:map(fun x=>number(digits f x))(catalog_bank ts)=catalog_bank ts).
 { rewrite <-(map_id(catalog_bank ts)) at 2;apply map_ext_in;intros x I.
   apply digits_number;exact(proj1(Forall_forall _ _) Fit x I). }
 rewrite Same;unfold view,old_catalog;cbn [gathered_levels];apply map_ext;intros [s n];reflexivity.
Qed.
Lemma seed_size ts q f:operands_size ts<=q ->
 let t:=RadixGatherSeed.pad f(tokens ts f) in
 leaves t<=size_bound q /\ height t<=NetBits.exponent q+2.
Proof.
 intros M t. pose proof (RadixGatherSeed.padded_contents f(tokens ts f))as P;fold t in P.
 rewrite token_contents in P;split.
 - rewrite <-seq_length,P,length_app,length_map,data_length;cbn [length];unfold size_bound;lia.
 - assert(H:opt_height(tokens ts f)<=Nat.log2_up(S(length(catalog_bank ts)))) by apply pack_rows_height.
   rewrite data_length in H;unfold t,RadixGatherSeed.pad.
   destruct(tokens ts f)as [u|];[|cbn;lia].
   cbn [opt_height] in H;cbn [height];rewrite Nat.max_0_r.
   assert (L:Nat.log2_up(S(S(operands_size ts)))<=NetBits.exponent q)
   by(unfold NetBits.exponent;apply Nat.log2_up_le_mono;lia). eapply Nat.le_trans;[apply le_n_S;exact(Nat.le_trans _ _ _ H L)|lia].
Qed.
Lemma seed_layout ts q f:
 let ws:=tokens ts f in let p:=RadixGatherSeed.pad f ws in let t:=seed(coord q) f ws in
 RadixScatterNext.address_width t (aw(coord q)) /\ RadixRankBits.width t f /\
 RadixRankPorts.height t=height p /\ RadixRankPorts.leaves t=leaves p.
Proof.
 intros ws p t.
 assert(All:Forall(fun x:list bool=>length x=f)(seq_of p)).
 { unfold p;rewrite RadixGatherSeed.padded_contents,Forall_app;split;[apply tokens_width|constructor;[apply repeat_length|constructor]]. }
 destruct(@RadixGatherSeedHost.swapped_layout (coord q) f(RadixGatherSeed.numbered(coord q)p)
 (RadixGatherSeed.number_width _ _)(RadixGatherSeed.tokens_numbered _ _ All))as [A [W [H K]]].
 destruct(RadixGatherSeed.rank_shape p (coord q))as [L D];split;[exact A|];split;[exact W|split;etransitivity;eassumption].
Qed.
Definition entry_rounds c h f:=1+(3*h+1)+1+(1+c*(6*h+5))+(3*h+3*c+f+5)+1.
Definition entry_work c k f:=1+4*k+1+(1+c*(8*k+3))+(3*c+f+8)*k+1.
Lemma round_scale c h f m:0<m->entry_rounds(c*m)(h*m)(f*m)<=entry_rounds c h f*m^2.
Proof.
 intro M;set(a:=6*h+8*c+f);set(g:=6*c*h).
 replace (entry_rounds(c*m)(h*m)(f*m))with (10+a*m+g*m^2) by(unfold entry_rounds,a,g;rewrite Nat.pow_2_r;ring).
 replace (entry_rounds c h f*m^2)with(10*m^2+a*m^2+g*m^2) by(unfold entry_rounds,a,g;rewrite Nat.pow_2_r;ring).
 apply Nat.add_le_mono_r,Nat.add_le_mono;[|apply Nat.mul_le_mono_l];rewrite Nat.pow_2_r;nia.
Qed.
Lemma work_scale c k f u m:0<u->0<m->entry_work(c*m)(k*u)(f*m)<=entry_work c k f*(u*m).
Proof.
 intros U M;set(a:=12*k);set(g:=3*c);set(v:=(11*c+f)*k).
 replace (entry_work(c*m)(k*u)(f*m))with (4+a*u+g*m+v*(u*m))by(unfold entry_work,a,g,v;ring).
 replace (entry_work c k f*(u*m))with (4*(u*m)+a*(u*m)+g*(u*m)+v*(u*m))by(unfold entry_work,a,g,v;ring).
 apply Nat.add_le_mono_r,Nat.add_le_mono;[apply Nat.add_le_mono|];try apply Nat.mul_le_mono_l;nia.
Qed.
Definition front_factor p:=entry_rounds p 3 p+2+1000*p^2.
Definition work_factor p:=entry_work p 10 p+2+1000*10*p.
Definition factor b:=front_factor(b+27)+work_factor(b+27).
Lemma add_budget d e u a v:0<u->d<=a*u->e<=2+v*u->d+e<=(a+2+v)*u.
Proof. intros U D E;rewrite !Nat.mul_add_distr_r;lia. Qed.
Lemma round_polynomial g m p:m*(g*(p*m)^2)=(g*p^2)*m^3.
Proof. rewrite !Nat.pow_2_r;change (m^3) with (m*(m*(m*1)));ring. Qed.
Lemma work_polynomial g n u m p:m*(g*(n*u)*(p*m))=(g*n*p)*(u*m^2).
Proof. rewrite Nat.pow_2_r;ring. Qed.
Lemma serial_allowance b q j k h f c d v e z:
 let l:=width_bound b q in let m:=NetBits.exponent q in
 j<=m-> k<=size_bound q ->h<=m+2-> f<=l ->c<=l ->
 d<=entry_rounds c h f ->v<=entry_work c k f ->
 e<=2+j*(1000*(l+2)^2) ->z<=2+j*(1000*(size_bound q+1)*(l+2))->
 d+e<=factor b*m^3 /\ v+z<=factor b*(q+1)*m^2.
Proof.
 intros l m J K H F C D V E Z. set(p:=b+27).
 assert(M:0<m)by apply NetBits.exponent_pos.
 assert(L:l+2<=p*m)by(unfold l,width_bound,p;fold m;nia).
 assert(T:h<=3*m)by lia. assert(B:size_bound q+1<=10*(q+1))by(unfold size_bound;lia).
 assert(Co:c<=p*m)by lia. assert(Fw:f<=p*m)by lia. assert(Kw:k<=10*(q+1))by lia.
 assert(R:j*(1000*(l+2)^2)<=m*(1000*(p*m)^2))
   by(apply Nat.mul_le_mono;[exact J|apply Nat.mul_le_mono_l,Nat.pow_le_mono_l,L]).
 assert(Y:j*(1000*(size_bound q+1)*(l+2))<=m*(1000*(10*(q+1))*(p*m)))
   by(apply Nat.mul_le_mono;[exact J|apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l,B|exact L]]).
 split.
 - transitivity(front_factor p*m^3);[|apply Nat.mul_le_mono_r;unfold factor;fold p;lia].
   apply add_budget;[apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia| |].
   + eapply Nat.le_trans;[exact D|]. transitivity(entry_rounds(p*m)(3*m)(p*m)).
     * unfold entry_rounds;RadixLevelRun.order_expression.
     * eapply Nat.le_trans;[apply round_scale,M|apply Nat.mul_le_mono_l,Nat.pow_le_mono_r;lia].
   + eapply Nat.le_trans;[exact E|];apply Nat.add_le_mono_l.
     eapply Nat.le_trans;[exact R|];apply Nat.eq_le_incl,round_polynomial.
 - rewrite <-Nat.mul_assoc. transitivity(work_factor p*((q+1)*m^2));[|apply Nat.mul_le_mono_r;unfold factor;fold p;lia].
   apply add_budget;[apply Nat.mul_pos_pos;[lia|apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia]| |].
   + eapply Nat.le_trans;[exact V|]. transitivity(entry_work(p*m)(10*(q+1))(p*m)).
     * unfold entry_work;RadixLevelRun.order_expression.
     * eapply Nat.le_trans;[apply work_scale;lia|]. apply Nat.mul_le_mono_l,Nat.mul_le_mono_l;clear -M;rewrite Nat.pow_2_r;nia.
   + eapply Nat.le_trans;[exact Z|];apply Nat.add_le_mono_l.
     eapply Nat.le_trans;[exact Y|];apply Nat.eq_le_incl,work_polynomial.
Qed.
(** One finite table seeds real rank lanes from the bits of the token bank,
    runs every doubling level and delivers the exact catalog at its port. *)
Theorem catalog {A:Set} b:0<b->exists C,forall q ts acc(o:term RadixLevelHost.symbol A),
 operands_size ts<=q -> Forall(fun x=>x<2^field_bits b q)(catalog_bank ts) ->
 let j:=RadixCatalog.exponent ts in let f:=field_bits b q in let n:=Serial.bits b q in
 let a:=aw(coord q) in let loop:=RadixLevelDriver.loop(RadixLevelDriver.program a f(schedule ts q 0 j))acc o in
 exists last hs d v,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table
 (RadixGatherSeedHost.input f(coord q)(tokens ts f)loop) d v (RadixLevelDriver.exit_ last(RadixLevelRun.stack hs acc)o) /\
 map names hs=map(view q ts)(seq 0 j) /\ names last=view q ts j /\
 RadixRankBits.width last f /\ RadixScatterNext.address_width last a /\
 layout a f(size_bound q)(width_bound b q) last /\ Forall(layout a f(size_bound q)(width_bound b q)) hs /\
 d<=C*(n+1) /\ v<=C*(n+1)*Nat.log2_up(n+2).
Proof.
 intro B;destruct (@RadixFront.front_budget b (factor b) 3 B)as [C Budget];exists C.
 intros q ts acc o Fits Tokens j f n a loop. set(t:=seed(coord q) f(tokens ts f));set(p:=RadixGatherSeed.pad f(tokens ts f)).
 destruct(@RadixGatherSeedHost.token_seed A f (coord q)(tokens ts f)loop(tokens_width ts f))
 as [d [v [Go [D V]]]].
 destruct(@seed_layout ts q f)as [Ad [W [Ht K]]];fold t p in Ad,W,Ht,K;fold t p in Go,D,V.
 destruct(@seed_size ts q f Fits)as [N H];fold p in N,H.
 destruct(@budgets b q ts 0 B Fits)as [AL [FL _]].
 set(l:=width_bound b q);set(m:=NetBits.exponent q);fold l in AL,FL;fold a in AL;fold f in FL;fold m in H.
 assert(E:0<m)by apply NetBits.exponent_pos.
 assert(L:m<=l)by(unfold l,width_bound;fold m;nia).
 assert(J:j<=m)by(unfold j,RadixCatalog.exponent,m,NetBits.exponent;apply Nat.log2_up_le_mono;lia).
 destruct(@levels A b q ts B Fits j 0 t acc o (@token_values ts q f Fits Tokens) Ad W
 (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ K) N) ltac:(eapply Nat.le_trans;[apply Nat.eq_le_incl;exact Ht|lia]))
 as (last & hs & e & z & End & Hist & Last & AW & WW & Full & All & R & Y).
 exists last,hs,(d+e),(v+z);split;[eapply RAMPortTrace.link;[exact Go|exact End]|].
 split;[exact Hist|];split;[exact Last|];split;[exact WW|];split;[exact AW|];split;[exact Full|];split;[exact All|].
 assert(Coord:coord q<=l)by (unfold a,aw in AL;lia).
 destruct(@serial_allowance b q j(leaves p)(height p) f(coord q)d v e z J N H FL Coord D V R Y)as [RR YY].
 exact (Budget q 0 (d+e)(v+z) (Nat.le_0_l _) RR YY).
Qed.
Print Assumptions catalog.
