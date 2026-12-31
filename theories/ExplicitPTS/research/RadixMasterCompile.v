From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector NetFrontRates PRAMNames Intervals CompactScope CompactRecords RecordCodec RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixMasterRaw RadixMasterPorts RadixMasterSocket RadixMasterHeader RadixScatterNextInstalled RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Compiler.
Context {T:Set}(b:nat)(j:RadixMasterFeed.label b->T)(i:RadixScatterNextMaster.symbol->T)(pos:T->bool)(rules:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (fp:forall x,pos(j x)=RadixMasterFeed.pos x)(fh:forall p n h,RadixMasterFeed.table p n=Some h->rules(j p)(j n)=Some(place j h)).
Hypotheses (mp:forall x,pos(i x)=RadixScatterNextMaster.positive x)(mh:forall p n,rules(i p)(i n)=option_map(place i)(RadixScatterNextMaster.table p n)).
Hypothesis alignment:forall x,j(RadixMasterFeed.Native b x)=i(RadixMasterPorts.slot x).
Definition continuation q lib m rs rr bank:=
 let e:=NetBits.exponent q in let w:=NetBits.width(S b)q in let k:=S(S(S w))in let F:=6+2*e in
 let a:=RadixArgumentLayout.total(RadixJointInput.args lib)in rename j(RadixMasterFeed.c RadixMasterFeed.Run[
 RadixMasterHeader.blank b F;RadixMasterHeader.blank b(w+4*e);RadixMasterHeader.original b(digits k a);RadixMasterSocket.keep b k lib m rs rr bank]).
Definition compiled q lib m rs rr bank:=let os:=RadixOperands.file_operands lib in let f:=RadixScatterNextInputs.field_for_words q in
 RadixScatterNextInstalled.result i(RadixLevelGather.aw f)(RadixCatalogCost.field_bits(S b)q)(RadixScatterNextFinish.batch_list os f)f
 (length(RadixCatalog.catalog_bank os))(RadixCatalog.padded_atlas os)(repeat false(NetBits.width(S b)q))(continuation q lib m rs rr bank).
Lemma same_term {L U:Set}(l r:L->T)(E:forall s,l s=r s)(t:term L U):rename l t=rename r t.
Proof. induction t using terms;cbn;[reflexivity|rewrite E;f_equal;induction H;cbn;congruence]. Qed.
Lemma handoff q lib m rs rr bank:
 let w:=NetBits.width(S b)q in let f:=RadixScatterNextInputs.field_for_words q in let os:=RadixOperands.file_operands lib in
 place j(RadixMasterSocket.launch b q lib m rs rr bank)=
 RadixScatterNextInstalled.entry i f(length(RadixCatalog.catalog_bank os))(RadixCatalog.padded_atlas os)(repeat false w)(continuation q lib m rs rr bank).
Proof. intros w f os;unfold RadixMasterSocket.launch,RadixMasterHeader.launched,RadixScatterNextInstalled.entry;
 unfold RadixMasterHeader.to_atlas,RadixMasterHeader.native_word,RadixScatterNextMasterJob.source,RadixScatterNextMasterJob.raw,RadixScatterNextMaster.word,
 RadixMasterFeed.pair,RadixScatterNextMaster.pair;cbn[place rename map];rewrite !rename_twice,RadixPaddedGather.data_length;
 rewrite !alignment;fold f os w.
 assert(D:forall (t:term RadixPorts.symbol unit),rename(fun s=>j(RadixMasterHeader.tos b s))t=rename(fun s=>i(RadixScatterNextMaster.sort s))t).
 { intro t;apply same_term;intro s;apply(alignment(RadixMasterFeed.Data s)). }
 rewrite !D;reflexivity. Qed.
Lemma lift g h d v:RadixBackendWire.path (@RadixMasterFeed.pos b)(@RadixMasterFeed.table b)g d v h->
 RAMPortTrace.path pos rules(@place _ _ j unit g)d v(place j h).
Proof. intro P;induction P;[constructor|];eapply RAMPortTrace.step;[|exact IHP];destruct H;apply RAMPortTrace.firing.
 exact(@RadixScatterNextOpen.relabel_hit _ _ j (@RadixMasterFeed.pos b) pos (@RadixMasterFeed.table b)rules fp fh unit _ _ _ H). Qed.
Definition legal ws(g:graph T unit):=let q:=length ws in let f:=5+NetBits.width(S b)q in
 if RadixBackendScope.accepted false ws then exists lib m rs rr ids bank,
 CompactRecords.parse(records(map number ws))=Some lib /\scoped_file lib=true /\
 NetWords.regular(Nat.log2_up q)bank /\NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q) /\
 let ts:=RadixJointBounds.forest lib in RadixInternKeys.valid f m rs /\
 Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids /\g=compiled q lib m rs rr bank
 else g=place j(RadixMasterRaw.reject b).
Definition charge:=(800*1000)*(b+8).
Theorem raw bs:exists g d v,RAMPortTrace.path pos rules(place j(RadixMasterRaw.input b bs))d v g /\
 ((exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=NetBits.width(S b)(length ws))ws /\legal ws g) \/
 ((forall q,length bs<>Serial.bits(S b)q) /\g=place j(RadixMasterRaw.reject b))) /\
 d<=charge*(length bs+2) /\v<=charge*(length bs+2)*Nat.log2_up(length bs+2).
Proof. destruct(@RadixMasterRaw.raw b bs)as[g[d[P[O D]]]];pose proof(lift P)as Run.
 assert(Lo:1<=Nat.log2_up(length bs+2))by(change(Nat.log2_up 2<=Nat.log2_up(length bs+2));apply Nat.log2_up_le_mono;lia).
 assert(RejectCost:d<=charge*(length bs+2) /\d<=charge*(length bs+2)*Nat.log2_up(length bs+2))by(unfold charge;nia).
 destruct O as[[ws[C[Wd Result]]]|[Bad ->]].
 - unfold RadixMasterRaw.classified in Result;set(q:=length ws)in *;destruct(RadixBackendScope.accepted false ws)eqn:OK.
   + destruct Result as[lib[m[rs[rr[ids[bank[Parse[Sc[Rg[Eq[Good[Roots[Names ->]]]]]]]]]]]]].
     set(os:=RadixOperands.file_operands lib);assert(Budget:RadixCatalog.operands_size os<=q)by(pose proof(RadixAtlasFields.pin_bound _ Parse)as B;now rewrite length_map in B).
     destruct(@RadixScatterNextInstalled.levels T i pos rules mp mh unit (S b) q os(repeat false(NetBits.width(S b)q))(continuation q lib m rs rr bank)
     ltac:(lia) Budget(repeat_length _ _))as[r[v[Go[R V]]]];rewrite handoff in Run.
     exists(compiled q lib m rs rr bank),(d+r),(d+v);split;[eapply RAMPortTrace.link;[exact Run|exact Go]|split].
     * left;exists ws;split;[exact C|split;[exact Wd|unfold legal;fold q;rewrite OK;exists lib,m,rs,rr,ids,bank;repeat first[assumption|split];reflexivity]].
     * assert(E:Serial.bits(S b)q=length bs)by(rewrite <-C;apply eq_sym;apply(length_uniform _ _ Wd)).
       rewrite E in R,V;unfold charge;nia.
   + subst g;exists(place j(RadixMasterRaw.reject b)),d,d;split;[exact Run|split;[left;exists ws;split;[exact C|split;[exact Wd|unfold legal;now rewrite OK]]|exact RejectCost]].
 - exists(place j(RadixMasterRaw.reject b)),d,d;split;[exact Run|split;[right;auto|exact RejectCost]]. Qed.
End Compiler.
