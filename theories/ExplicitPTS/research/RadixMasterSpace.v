From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector NetFrontRates PRAMNames Intervals CompactScope CompactRecords RecordCodec PRAMPortSignature RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft NetPortDiscipline.
From PTSrk.ExplicitPTS.research Require RadixMasterRaw RadixMasterPorts RadixMasterSocket RadixMasterHeader RadixScatterNextInstalled RadixScatterNextOpen RadixPositiveSpace RadixMasterCompile.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module F:=RadixMasterFeed. Module M:=RadixMasterCompile.
Definition raw_cap b n:=n+b+8+(24+S b)*((13*2800+5000*(S b)+4000)*(n+2)).
Section Source.
Variable b:nat.
Definition data s:=@F.Front b(RadixSerialCatalog.dat s).
Fixpoint word(bs:list bool):term (F.label b) unit:=match bs with []=>node(data NetWords.E)[]|v::tl=>node(data(NetWords.Digit v))[word tl]end.
Definition reader q:=@F.Front b(RadixSerialCatalog.bit q).
Definition start:=@F.Front b RadixSerialCatalog.start.
Lemma stream_ bs:rename(@F.Front b)(PRAMPortData.datum RadixSerialCatalog.dat(fun _=>var tt)(NetBits.stream bs))=word bs.
Proof. induction bs;[reflexivity|cbn [NetBits.stream PRAMPortData.datum rename word map];now rewrite IHbs]. Qed.
Lemma marks_ n:rename(@F.Front b)(PRAMPortData.datum RadixSerialCatalog.dat(fun _=>var tt)(NetBits.unary n))=word(repeat false n).
Proof. induction n;[reflexivity|change(node(data(NetWords.Digit false))[rename(@F.Front b)(PRAMPortData.datum RadixSerialCatalog.dat(fun _=>var tt)(NetBits.unary n))]=node(data(NetWords.Digit false))[word(repeat false n)]);now rewrite IHn]. Qed.
Lemma beginning bs:RadixMasterRaw.input b bs=equation(word bs)(node(reader NetBits.Boundary)[word [];word [];word [];word(repeat false(S b));node start[var tt]]).
Proof. set(v:=fun _:nat=>@var RadixSerialCatalogPorts.label unit tt);lazymatch goal with |- _ = ?rhs => change(equation(rename(@F.Front b)(PRAMPortData.datum RadixSerialCatalog.dat v(NetBits.stream bs)))(node(reader NetBits.Boundary)[word [];word [];word [];rename(@F.Front b)(PRAMPortData.datum RadixSerialCatalog.dat v(NetBits.unary(NetBits.width(S b)0)));node start[var tt]])=rhs)end.
 unfold v;replace(NetBits.width(S b)0)with(S b)by(change(S b=S b*1);lia);now rewrite stream_,marks_. Qed.
Lemma word_shape bs:term_arity(@F.aux b)(word bs)=true /\ agents(word bs)=S(length bs).
Proof. induction bs as[|v bs [Form Count]];[split;reflexivity|cbn [word term_arity length agents map fold_right forallb];change(F.aux(data(NetWords.Digit v)))with 1;rewrite Form,Count;cbn;lia || auto]. Qed.
Lemma sized_input bs:legal(@F.aux b)(RadixMasterRaw.input b bs) /\ size(RadixMasterRaw.input b bs)<=length bs+b+8.
Proof. rewrite beginning;destruct(word_shape bs)as[A Size],(word_shape(repeat false(S b)))as[C Count];rewrite repeat_length in Count.
 split;[split;[exact I|cbn [graph_arity term_arity forallb length];now rewrite A,C]|cbn [size agents fold_right map];rewrite Size,Count;cbn;lia]. Qed.
Theorem raw_storage bs g d:RadixBackendWire.path (@F.pos b)(@F.table b)(RadixMasterRaw.input b bs)d d g->
 d<=(13*2800+5000*(S b)+4000)*(length bs+2)->size g<=raw_cap b(length bs).
Proof. intros Run Work;destruct(sized_input bs)as[Legal Source];pose proof(@RadixPositiveSpace.wire_size _ (@F.pos b)(@F.aux b)(@F.table b)(24+S b)(@F.signature b)_ _ _ _ _ Run Legal)as V;unfold raw_cap;eapply Nat.le_trans;[exact V|apply Nat.add_le_mono;[exact Source|apply Nat.mul_le_mono_l,Work]]. Qed.
End Source.
Section Compiler.
Context {T:Set}(b:nat)(j:RadixMasterFeed.label b->T)(i:RadixScatterNextMaster.symbol->T)(pos:T->bool)(rules:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (fp:forall x,pos(j x)=RadixMasterFeed.pos x)(fh:forall p n h,RadixMasterFeed.table p n=Some h->rules(j p)(j n)=Some(place j h)).
Hypotheses (mp:forall x,pos(i x)=RadixScatterNextMaster.positive x)(mh:forall p n,rules(i p)(i n)=option_map(place i)(RadixScatterNextMaster.table p n)).
Hypothesis alignment:forall x,j(RadixMasterFeed.Native b x)=i(RadixMasterPorts.slot x).
Local Abbreviation continuation:=(@M.continuation T b j).
Local Abbreviation compiled:=(@M.compiled T b j i).
Local Abbreviation charge:=(M.charge b).
Definition legal n ws(g:graph T unit):=let q:=length ws in let f:=5+NetBits.width(S b)q in
 if RadixBackendScope.accepted false ws then exists lib m rs rr ids bank,
 CompactRecords.parse(records(map number ws))=Some lib /\scoped_file lib=true /\
 NetWords.regular(Nat.log2_up q)bank /\NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q) /\
 let ts:=RadixJointBounds.forest lib in RadixInternKeys.valid f m rs /\
 Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids /\size(RadixMasterSocket.launch b q lib m rs rr bank)<=raw_cap b n /\g=compiled q lib m rs rr bank
 else g=place j(RadixMasterRaw.reject b).
Theorem raw_with_size bs:exists g d v,RAMPortTrace.path pos rules(place j(RadixMasterRaw.input b bs))d v g /\
 ((exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=NetBits.width(S b)(length ws))ws /\legal(length bs)ws g) \/
 ((forall q,length bs<>Serial.bits(S b)q) /\g=place j(RadixMasterRaw.reject b))) /\
 d<=charge*(length bs+2) /\v<=charge*(length bs+2)*Nat.log2_up(length bs+2).
Proof. destruct(@RadixMasterRaw.raw b bs)as[g[d[P[O D]]]];pose proof(@raw_storage b bs _ _ P D)as Space;pose proof(@M.lift T b j pos rules fp fh _ _ _ _ P)as Run.
 assert(Lo:1<=Nat.log2_up(length bs+2))by(change(Nat.log2_up 2<=Nat.log2_up(length bs+2));apply Nat.log2_up_le_mono;lia).
 assert(RejectCost:d<=charge*(length bs+2) /\d<=charge*(length bs+2)*Nat.log2_up(length bs+2))by(unfold M.charge;nia).
 destruct O as[[ws[C[Wd Result]]]|[Bad ->]].
 - unfold RadixMasterRaw.classified in Result;set(q:=length ws)in *;destruct(RadixBackendScope.accepted false ws)eqn:OK.
   + destruct Result as[lib[m[rs[rr[ids[bank[Parse[Sc[Rg[Eq[Good[Roots[Names ->]]]]]]]]]]]]].
     set(os:=RadixOperands.file_operands lib);assert(Budget:RadixCatalog.operands_size os<=q)by(pose proof(RadixAtlasFields.pin_bound _ Parse)as B;now rewrite length_map in B).
     destruct(@RadixScatterNextInstalled.levels T i pos rules mp mh unit (S b) q os(repeat false(NetBits.width(S b)q))(continuation q lib m rs rr bank)
     ltac:(lia) Budget(repeat_length _ _))as[r[v[Go[R V]]]];rewrite (@M.handoff T b j i alignment) in Run.
     exists(compiled q lib m rs rr bank),(d+r),(d+v);split;[eapply RAMPortTrace.link;[exact Run|exact Go]|split].
     * left;exists ws;split;[exact C|split;[exact Wd|unfold legal;fold q;rewrite OK;exists lib,m,rs,rr,ids,bank;repeat first[assumption|split];reflexivity]].
     * assert(E:Serial.bits(S b)q=length bs)by(rewrite <-C;apply eq_sym;apply(length_uniform _ _ Wd)).
       rewrite E in R,V;unfold M.charge;nia.
   + subst g;exists(place j(RadixMasterRaw.reject b)),d,d;split;[exact Run|split;[left;exists ws;split;[exact C|split;[exact Wd|unfold legal;now rewrite OK]]|exact RejectCost]].
 - exists(place j(RadixMasterRaw.reject b)),d,d;split;[exact Run|split;[right;auto|exact RejectCost]]. Qed.
End Compiler.

Print Assumptions raw_with_size.
