From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector NetFrontRates PRAMNames Intervals CompactScope CompactRecords RecordCodec RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixFinalPorts RadixMasterSpace RadixPortUnion.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Compiler.
Context {T:Set}(b:nat)(j:RadixMasterFeed.label b->T)(i:RadixScatterNextMaster.symbol->T)(pos:T->bool)(rules:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (fp:forall x,pos(j x)=RadixMasterFeed.pos x)(fh:forall p n h,RadixMasterFeed.table p n=Some h->rules(j p)(j n)=Some(place j h)).
Hypotheses (mp:forall x,pos(i x)=RadixScatterNextMaster.positive x)(mh:forall p n,rules(i p)(i n)=option_map(place i)(RadixScatterNextMaster.table p n)).
Hypothesis alignment:forall x,j(RadixMasterFeed.Native b x)=i(RadixMasterPorts.slot x).
Variable out:term T unit.
Local Abbreviation sub:=(fun _:unit=>out).
Local Abbreviation compiled:=(@RadixMasterCompile.compiled T b j i).
Local Abbreviation continuation:=(@RadixMasterCompile.continuation T b j).
Local Abbreviation input:=(fun bs=>graft j sub(RadixMasterRaw.input b bs)).
Local Abbreviation reject:=(graft j sub(RadixMasterRaw.reject b)).
Local Abbreviation fee:=(RadixMasterCompile.charge b).
Lemma before f cap vs ww o:sub_graph sub(RadixScatterNextInstalled.entry i f cap vs ww o)=
 RadixScatterNextInstalled.entry i f cap vs ww(sub_term sub o).
Proof. unfold RadixScatterNextInstalled.entry;cbn[sub_graph sub_term map];rewrite (@RadixScatterNextInstalled.closed_object _ _ _ _ i (fun A:Set=>@RadixScatterNextMasterJob.source A f cap vs ww)(fun A B k=>@RadixScatterNextMasterJob.sub_source A B k f cap vs ww)sub);reflexivity. Qed.
Lemma after aw rw bs f cap vs ww o:sub_graph sub(RadixScatterNextInstalled.result i aw rw bs f cap vs ww o)=
 RadixScatterNextInstalled.result i aw rw bs f cap vs ww(sub_term sub o).
Proof. unfold RadixScatterNextInstalled.result;cbn[sub_graph sub_term map];
 rewrite (@RadixScatterNextInstalled.closed_object _ _ _ _ i (fun A:Set=>@RadixScatterNextMasterJob.source A f cap vs ww)(fun A B k=>@RadixScatterNextMasterJob.sub_source A B k f cap vs ww)sub),
 (@RadixScatterNextInstalled.closed_object _ _ _ _ i (fun A:Set=>@RadixScatterNextFinish.native_program aw rw A bs)(fun A B k=>@RadixScatterNextInstalled.sub_program A B k aw rw bs)sub);reflexivity. Qed.
Definition legal n ws(g:graph T unit):=let q:=length ws in let f:=5+NetBits.width(S b)q in
 if RadixBackendScope.accepted false ws then exists lib m rs rr ids bank,
 CompactRecords.parse(records(map number ws))=Some lib /\scoped_file lib=true /\
 NetWords.regular(Nat.log2_up q)bank /\NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q) /\
 let ts:=RadixJointBounds.forest lib in RadixInternKeys.valid f m rs /\
 Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids /\size(RadixMasterSocket.launch b q lib m rs rr bank)<=RadixMasterSpace.raw_cap b n /\g=sub_graph sub(compiled q lib m rs rr bank)
 else g=reject.
Theorem raw bs:exists g d v,RAMPortTrace.path pos rules(input bs)d v g /\
 ((exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=NetBits.width(S b)(length ws))ws /\legal(length bs)ws g) \/
 ((forall q,length bs<>Serial.bits(S b)q) /\g=reject)) /\d<=fee*(length bs+2) /\v<=fee*(length bs+2)*Nat.log2_up(length bs+2).
Proof. destruct(@RadixMasterRaw.raw b bs)as[g[d[P[O D]]]];pose proof(@RadixMasterSpace.raw_storage b bs _ _ P D)as Space;
 pose proof(@RadixBackendWire.physical _ _ pos rules _ _ _ _ (@RadixPortUnion.grafted _ _ _ _ j sub _ _ _ _ fp fh _ _ _ _ P))as Run.
 assert(Lo:1<=Nat.log2_up(length bs+2))by(change(Nat.log2_up 2<=Nat.log2_up(length bs+2));apply Nat.log2_up_le_mono;lia).
 assert(RejectCost:d<=fee*(length bs+2) /\d<=fee*(length bs+2)*Nat.log2_up(length bs+2))by(unfold RadixMasterCompile.charge;nia).
 destruct O as[[ws[C[Wd Result]]]|[Bad ->]].
 - unfold RadixMasterRaw.classified in Result;set(q:=length ws)in *;destruct(RadixBackendScope.accepted false ws)eqn:OK.
   + destruct Result as[lib[m[rs[rr[ids[bank[Parse[Sc[Rg[Eq[Good[Roots[Names ->]]]]]]]]]]]]].
     set(os:=RadixOperands.file_operands lib);assert(Budget:RadixCatalog.operands_size os<=q)by(pose proof(RadixAtlasFields.pin_bound _ Parse)as B;now rewrite length_map in B).
     destruct(@RadixScatterNextInstalled.levels T i pos rules mp mh unit (S b) q os(repeat false(NetBits.width(S b)q))(sub_term sub(continuation q lib m rs rr bank))
     ltac:(lia) Budget(repeat_length _ _))as[r[v[Go[R V]]]];unfold graft in Run at 2;rewrite (@RadixMasterCompile.handoff T b j i alignment),before in Run.
     exists(sub_graph sub(compiled q lib m rs rr bank)),(d+r),(d+v);split;[unfold RadixMasterCompile.compiled;rewrite after;eapply RAMPortTrace.link;[exact Run|exact Go]|split].
     * left;exists ws;split;[exact C|split;[exact Wd|unfold legal;fold q;rewrite OK;exists lib,m,rs,rr,ids,bank;repeat first[assumption|split];reflexivity]].
     * assert(E:Serial.bits(S b)q=length bs)by(rewrite <-C;apply eq_sym;apply(length_uniform _ _ Wd)). rewrite E in R,V;unfold RadixMasterCompile.charge;nia.
   + subst g;exists reject,d,d;split;[exact Run|split;[left;exists ws;split;[exact C|split;[exact Wd|unfold legal;now rewrite OK]]|exact RejectCost]].
 - exists reject,d,d;split;[exact Run|split;[right;auto|exact RejectCost]]. Qed.
End Compiler.
Section Native.
Variable b:nat.
Local Abbreviation j:=(@RadixFinalPorts.source b).
Local Abbreviation i:=(@RadixFinalPorts.master b).
Local Abbreviation p:=(@RadixFinalPorts.pos b).
Local Abbreviation t:=(@RadixFinalPorts.table b).
Definition output {A:Set}(o:term(RadixFinalPorts.label b)A):=@RadixFinalPorts.c b _ RadixFinalPorts.Result[o].
Definition input bs:=graft j(fun _:unit=>output(var tt))(RadixMasterRaw.input b bs).
Definition rejected:=graft j(fun _:unit=>output(var tt))(RadixMasterRaw.reject b).
Lemma reject:RAMPortTrace.path p t rejected 1 1(@RadixFinalPorts.flag b _ false(var tt)).
Proof. apply RAMPortTrace.one,RAMPortTrace.firing;reflexivity. Qed.
Lemma bool_word {A:Set}z(o:term(RadixFinalPorts.label b)A):let e:=node(RadixFinalPorts.data b NetWords.E)[] in let s:=if z:bool then node(RadixFinalPorts.data b(NetWords.Digit true))[e]else e in
 RAMPortTrace.path p t(equation s(output o))(if z then 2 else 1)(if z then 2 else 1)(@RadixFinalPorts.flag b _ z o).
Proof. destruct z;cbn zeta;[eapply RAMPortTrace.link with(n:=1)(w:=1)|];apply RAMPortTrace.one,RAMPortTrace.firing;reflexivity. Qed.
Definition outcome:=@legal _ b j i(output(var tt)).
Theorem prepared bs:exists g d v,RAMPortTrace.path p t(input bs)d v g /\
 ((exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=NetBits.width(S b)(length ws))ws /\outcome(length bs)ws g) \/
 ((forall q,length bs<>Serial.bits(S b)q) /\g=rejected)) /\d<=RadixMasterCompile.charge b*(length bs+2) /\v<=RadixMasterCompile.charge b*(length bs+2)*Nat.log2_up(length bs+2).
Proof. exact(@raw _ b j i p t (@RadixExecutePorts.source_pol b)(@RadixFinalPorts.source_hit b)(fun _=>eq_refl)(@RadixFinalPorts.master_table b)(fun _=>eq_refl)(output(var tt))bs). Qed.
End Native.
Print Assumptions prepared.
Print Assumptions bool_word.
