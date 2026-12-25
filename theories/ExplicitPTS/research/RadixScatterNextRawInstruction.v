From PTSrk.ExplicitPTS.research Require RadixGuarded.
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixOccurrenceGroups RadixPorts SparseViewNames
 RadixScatterNextInputs RadixScatterNextMultiPiece RadixScatterNextAllPieces RadixCatalog RadixCatalogCost RadixPaddedGather.
From PTSrk.ExplicitPTS.research Require RadixScatterNextCatalogRows RadixScatterNextPackBanks RadixScatterNextTemplates RadixScatterNextAtlasPackets RadixScatterNextCatalogPlan RadixScatterNextShared
 RadixScatterNextLinearTrace RadixScatterNextRealBanks RadixScatterNextLaunch RadixScatterNextSeams RadixLevelGather RadixStoredLevel RadixLevelDriver RadixLevelHost.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixScatterNextRealBanks. Module Y:=RadixScatterNextCatalogRows. Module B:=RadixScatterNextPackBanks. Module L:=RadixScatterNextLaunch. Module V:=RadixScatterNextAtlasPackets. Module P:=RadixScatterNextCatalogPlan.
Definition native x:=R.core(R.K.Core x).
Definition entry {X:Set} ts j f ww(r o:term RadixLevelHost.symbol X):=place L.Old(R.entry f j(length(catalog_bank ts))(padded_atlas ts)ww(rename native r)(rename native o)).
Lemma wire_word {X:Set} bs:rename L.Old(@R.word X bs)=L.word bs.
Proof. unfold R.word,L.word;rewrite rename_twice;reflexivity. Qed.
Lemma true_gauge {X:Set} n:rename L.Old(@B.fuel X n)=L.gauge n.
Proof. rewrite <-R.true_fuel,wire_word;reflexivity. Qed.
Lemma reservation {X:Set} f h j c k ww input par dir(r o:term RadixLevelHost.symbol X):
 place L.Old(R.reserve f h j c k ww(R.packet_graph f input)(R.parent_graph par)(R.affine_graph dir)(rename native r)(rename native o))=
 L.reserved f h (RadixScatterNextSeams.mask(S j)f)(digits f(2^j))(digits h k)(digits f c)ww(L.packets f input)(L.slots par)(L.programs dir)(rename L.native r)(rename L.native o).
Proof. unfold R.reserve,B.after,B.bus,L.reserved;cbn [place rename map];rewrite !wire_word,!true_gauge.
 unfold R.packet_graph,R.parent_graph,R.affine_graph,L.packets,L.slots,L.programs;rewrite !rename_twice;reflexivity. Qed.
Lemma mask_len k f:k<=f->length(RadixScatterNextSeams.mask k f)=f.
Proof. unfold RadixScatterNextSeams.mask;rewrite length_app,!repeat_length;lia. Qed.
Definition prep_charge {X:Set} ts q j ww(r o:term RadixLevelHost.symbol X):=let f:=field_for_words q in let h:=home_width ts j in let vs:=padded_atlas ts in let cap:=length(catalog_bank ts) in
 V.charge j f cap vs+R.pack_charge(R.rest ww(rename native r)(rename native o))f h j cap vs(Y.level_parents ts j)+(length ww+5*f+3*h+12).
Definition span_bound ts q j:=let k:=length(parents ts j)in let f:=field_for_words q in let h:=home_width ts j in
 let n:=1+piece_count(padded_atlas ts)+2*k in let kw:=S(keywidth f)in P.level_time(Nat.log2_up(S n)+kw)kw(S f+3*f)h(RadixLevelGather.aw f)f.
Theorem instruction {X:Set} b q ts j ww(r o:term RadixLevelHost.symbol X):
 0<b->operands_size ts<=q->j<RadixCatalog.exponent ts->length ww=NetBits.width b q->
 let f:=field_for_words q in let rw:=field_bits b q in let C:=prep_charge ts q j ww r o in
 exists d w,RadixScatterNextParallel.trail L.positive L.table(entry ts j f ww r o)d w
 (place L.native(equation(RadixLevelDriver.instruction(RadixLevelGather.aw f)rw(RadixStoredLevel.batch ts j f)r)o)) /\
 d<=C+span_bound ts q j /\ w<=C+P.bound ts q j.
Proof. intros B0 Fit J W f rw C;set(h:=home_width ts j);set(vs:=padded_atlas ts);set(c:=length(catalog_bank ts));set(ps:=Y.level_parents ts j).
 destruct(@P.catalog_instruction X b q ts j r o B0 Fit J)as[input[dir[par[d[w[In[D[Par[Native[Dt Wt]]]]]]]]]];fold f h vs c rw in In,D,Par,Native,Dt,Wt.
 pose proof(@R.catalog_banks X q ts j ww(rename native r)(rename native o)input par dir Fit J In D Par)as Source;fold f h vs c ps in Source.
 set(u:=V.charge j f c vs+R.pack_charge(R.rest ww(rename native r)(rename native o))f h j c vs ps).
 assert(Src:RadixScatterNextParallel.trail L.positive L.table(entry ts j f ww r o)u u
 (place L.Old(R.reserve f h j c(length ps)ww(R.packet_graph f input)(R.parent_graph par)(R.affine_graph dir)(rename native r)(rename native o)))).
 { apply RadixScatterNextLinearTrace.unary;pose proof(@RadixScatterNextLinearTrace.install _ _ _ _ L.Old B.positive L.positive B.table L.table(fun _=>eq_refl)L.previous (@var L.symbol X)_ _ _ Source)as S0.
 unfold graft in S0;rewrite !graph_id in S0;exact S0. }
 rewrite reservation in Src. destruct(@R.dimensions q ts j Fit J)as[JF _];fold f in JF.
 pose proof(@L.launch_fields X f h(RadixScatterNextSeams.mask(S j)f)(digits f(2^j))(digits h(length ps))(digits f c)ww
 (L.packets f input)(L.slots par)(L.programs dir)(rename L.native r)(rename L.native o)(@mask_len (S j)f ltac:(lia))(digits_length _ _)(digits_length _ _)(digits_length _ _)) as Launch.
 assert(RW:L.T.ranksize(length ww)f=rw)by(unfold rw,f,L.T.ranksize,field_for_words,field_bits;rewrite W;unfold NetBits.width;nia).
 rewrite RW,L.physical_start in Launch;set(v:=length ww+5*f+3*h+12)in *;pose proof(@RadixGuarded.lift _ _ L.core _ L.positive _ L.table
  (fun _=>eq_refl) L.core_table _ _ _ _ _ Native)as Last;rewrite place_twice in Last.
 exists(u+v+d),(u+v+w);repeat split.
 - eapply RadixScatterNextParallel.append;[eapply RadixScatterNextParallel.append;[exact Src|apply RadixScatterNextLinearTrace.unary,Launch]|exact Last].
 - change(u+v+d<=u+v+span_bound ts q j);apply Nat.add_le_mono_l,Dt.
 - change(u+v+w<=u+v+P.bound ts q j);apply Nat.add_le_mono_l,Wt. Qed.
Print Assumptions instruction.
Definition pack_bound f h (ps:list R.R.position) vs:=8*length(V.ds f vs)+30*length ps+5*f+10*h+29.
Lemma packing_cost {X:Set}(g:term B.symbol X)f h j c vs ps:R.pack_charge g f h j c vs ps<=pack_bound f h ps vs.
Proof. unfold R.pack_charge;pose proof(B.work_bound h f(R.donor_list g f c vs)(R.query_list g f h j ps)(R.slot_list g f ps)(R.jobs_list g f c j ps))as F.
 unfold R.donor_list,R.query_list,R.slot_list,R.jobs_list in F;rewrite !length_map,Y.probes_count,Y.programs_count in F;unfold pack_bound;eapply Nat.le_trans;[exact F|lia]. Qed.
Definition prep_bound ts q j w:=let f:=field_for_words q in let h:=home_width ts j in let vs:=padded_atlas ts in let cap:=length(catalog_bank ts) in let ps:=Y.level_parents ts j in
 ((69*f+108)*piece_count vs+(7*f+21)*length vs+(38*f+49)*S cap+20*f+43)+pack_bound f h ps vs+(w+5*f+3*h+12).
Lemma prep_bound_ok {X:Set} ts q j ww(r o:term RadixLevelHost.symbol X):operands_size ts<=q->j<RadixCatalog.exponent ts->
 prep_charge ts q j ww r o<=prep_bound ts q j(length ww).
Proof. intros Fit J;destruct(@R.dimensions q ts j Fit J)as[_[_[_[C _]]]];unfold prep_charge,prep_bound;apply Nat.add_le_mono_r,Nat.add_le_mono;[apply V.work_bound,C|apply packing_cost]. Qed.
Lemma catalog_scalars ts q j:operands_size ts<=q->let e:=NetBits.exponent q in let f:=field_for_words q in let h:=home_width ts j in
 0<e /\ e<=q+1 /\ f<=8*e /\ h<=e+4 /\ length(Y.level_parents ts j)<=7*(q+1) /\ piece_count(padded_atlas ts)<=6*(q+1) /\ length(padded_atlas ts)<=6*(q+1) /\ length(catalog_bank ts)<=q+1.
Proof. intros F e f h;pose proof(NetBits.exponent_pos q)as E;pose proof(NetBits.ex_bound q)as[_ Q];fold e in E,Q;pose proof(R.row_bound ts j)as Bound.
 assert(U:forall k,k+2<=2^(k+1))by(induction k;[reflexivity|replace(S k+1)with(S(k+1))by lia;rewrite Nat.pow_succ_r';lia]).
 assert(El:e<=q+1)by(unfold e,NetBits.exponent;apply Nat.log2_up_le_pow2;[lia|apply U]).
 assert(H:h<=e+4)by(unfold h,home_width;apply Nat.log2_up_le_pow2;[lia|];rewrite Nat.pow_add_r;change(2^4)with 16;lia).
 pose proof(atlas_piece_budget ts)as Pcs;change(piece_count(padded_atlas ts)<=6*operands_size ts)in Pcs. destruct(catalog_limits ts)as[Vn _].
 rewrite R.catalog_counts,data_length;unfold f,field_for_words;fold e;lia. Qed.
Lemma prep_one ts q j w:operands_size ts<=q->prep_bound ts q j w<=(60*100)*((q+1)*NetBits.exponent q)+w.
Proof. intro Fit;set(e:=NetBits.exponent q);set(f:=field_for_words q);set(h:=home_width ts j);set(vs:=padded_atlas ts);set(c:=length(catalog_bank ts));set(ps:=Y.level_parents ts j).
 destruct(@catalog_scalars ts q j Fit)as[E [El [F [H [K [P [V C]]]]]]];fold f e h vs c ps in E,El,F,H,K,P,V,C.
 pose proof(V.donor_count f vs)as D;assert(Ds:length(V.ds f vs)<=S(6*(q+1)))by lia.
 assert(T:prep_bound ts q j w<=((69*(8*e)+108)*(6*(q+1))+(7*(8*e)+21)*(6*(q+1))+(38*(8*e)+49)*S(q+1)+20*(8*e)+43)+
 (8*S(6*(q+1))+30*(7*(q+1))+5*(8*e)+10*(e+4)+29)+(w+5*(8*e)+3*(e+4)+12)).
 { unfold prep_bound,pack_bound;fold f h vs c ps;repeat first[apply Nat.le_refl|exact Ds|exact C|exact P|exact V|exact K|exact H|exact F|apply le_n_S|apply Nat.add_le_mono|apply Nat.mul_le_mono];try(apply le_S_n;exact Ds). }
 eapply Nat.le_trans;[exact T|];clear -E;nia. Qed.
Lemma span_one ts q j:operands_size ts<=q->span_bound ts q j<=(220*100)*((q+1)*NetBits.exponent q).
Proof. intro Fit;set(e:=NetBits.exponent q);set(f:=field_for_words q);set(h:=home_width ts j);set(vs:=padded_atlas ts);set(k:=length(parents ts j)).
 destruct(@catalog_scalars ts q j Fit)as[E[El[F[H[K[P[V C]]]]]]];rewrite R.catalog_counts in K;fold e f h k vs in E,El,F,H,K,P.
 pose proof(NetBits.ex_bound q)as[_ Q];fold e in Q.
 assert(G:Nat.log2_up(S(1+piece_count vs+2*k))<=e+5)by(apply Nat.log2_up_le_pow2;[lia|];rewrite Nat.pow_add_r;change(2^5)with 32;lia).
 assert(Z:span_bound ts q j<=P.level_time(e+5+S(8*e+8*e))(S(8*e+8*e))(S(8*e)+3*(8*e))(e+4)(S(8*e+8*e))(8*e)).
 { unfold span_bound,P.level_time,query_time,keywidth,RadixLevelGather.aw;fold f h vs k;repeat first[apply Nat.le_refl|exact G|exact H|exact F|apply le_n_S|apply Nat.add_le_mono|apply Nat.mul_le_mono]. }
 eapply Nat.le_trans;[exact Z|];unfold P.level_time,query_time;clear -E El;nia. Qed.
Definition level_charge ts q j w:=prep_bound ts q j w+P.bound ts q j.
From PTSrk.ExplicitPTS Require Import Serial RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require RadixWork RadixOperands.
Theorem serial_instruction_bounds {X:Set} b ws lib ww(r o:term RadixLevelHost.symbol X):parse(records ws)=Some lib->0<b->length ww=NetBits.width b(length ws)->
 let q:=length ws in let ts:=RadixOperands.file_operands lib in let f:=field_for_words q in let n:=Serial.bits b q in
 fold_right Nat.add 0(map(fun j=>level_charge ts q j(length ww))(seq 0(RadixCatalog.exponent ts)))<=2*((240*100)+b)*(n+1)*Nat.log2_up(n+2) /\
 forall j,j<RadixCatalog.exponent ts->exists d w,RAMPortTrace.path L.positive L.table(entry ts j f ww r o)d w
 (place L.native(equation(RadixLevelDriver.instruction(RadixLevelGather.aw f)(field_bits b q)(RadixStoredLevel.batch ts j f)r)o)) /\
 d<=2*((280*100)+b)*(n+1) /\ w<=level_charge ts q j(length ww).
Proof. intros Parse B0 W q ts f n;pose proof(RadixOperands.file_operand_budget lib)as F;pose proof(parse_storage _ _ Parse)as Raw;unfold records in Raw;rewrite length_map,length_seq in Raw.
 assert(Fit:operands_size ts<=q)by(unfold ts,q;assert(length ws/4<=length ws)by(apply Nat.Div0.div_le_upper_bound;lia);lia).
 set(e:=NetBits.exponent q);pose proof(@RadixWork.serial_padding b q B0)as Bytes;pose proof(@RadixWork.word_count_le_bits b q B0)as Words;fold e n in Bytes,Words.
 assert(WW:length ww=b*e)by(apply W).
 assert(Each:forall j,level_charge ts q j(length ww)<=((240*100)+b)*((q+1)*e)).
 { intro j;unfold level_charge;pose proof(@prep_one ts q j(length ww)Fit)as Pre;pose proof(@P.one_bound ts q j Fit)as St;fold e in Pre,St;nia. }
 assert(Sum:forall k i,fold_right Nat.add 0(map(fun j=>level_charge ts q j(length ww))(seq i k))<=k*(((240*100)+b)*((q+1)*e))).
 { induction k;intro i;[reflexivity|];cbn[map seq fold_right];specialize(IHk(S i));specialize(Each i);nia. }
 assert(Num:RadixCatalog.exponent ts<=Nat.log2_up(n+2))by(unfold RadixCatalog.exponent;apply Nat.log2_up_le_mono;lia).
 split;[eapply Nat.le_trans;[apply Sum|];nia|].
 intros j In;destruct(@instruction X b q ts j ww r o B0 Fit In W)as[d[w[Path[D Work]]]];exists d,w;repeat split;[apply RadixScatterNextParallel.actual,Path| |].
 - pose proof(@prep_bound_ok X ts q j ww r o Fit In)as Pre;pose proof(@prep_one ts q j(length ww)Fit)as Cost;pose proof(@span_one ts q j Fit)as Dt;fold e in Cost,Dt;nia.
 - unfold level_charge;apply Nat.le_trans with(m:=prep_charge ts q j ww r o+P.bound ts q j);[exact Work|apply Nat.add_le_mono_r,prep_bound_ok;assumption]. Qed.
Print Assumptions serial_instruction_bounds.
