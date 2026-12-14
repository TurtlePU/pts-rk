From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMPortData CompactRecords CompactScope RAMLayout RAMPlacement RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordCodec Serial.
From PTSrk.ExplicitPTS.research Require RadixCompactEvents RadixCompactIssued RadixCompactRetire RadixCompactOutput RadixCompactVerdict.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Checked.
Variable b:nat.
Local Abbreviation T:=(RadixCompactMachine.label b).
Local Abbreviation back:=(@RadixCompactMachine.back b).
Local Abbreviation right:=(@RadixCompactMachine.jobs b).
Local Abbreviation pos:=(@RadixCompactMachine.pos b).
Local Abbreviation tab:=(@RadixCompactMachine.table b).
Local Abbreviation resolve:=(fun x=>back(@RadixCompactRelease.resolver b x)).
Local Abbreviation st:=(@RadixCompactOpenRun.reg b).
Definition flag z:=place(fun s=>back(@RadixCompactRelease.final b s))(@RadixFinalPorts.flag b unit z(var tt)).
Lemma row r:right(RadixCompactHost.row r)=resolve(RadixResolvePorts.In(RadixCompactStream.key r)).
Proof. unfold RadixCompactMachine.jobs,RadixCompactMachine.engine,RadixCompactMachine.back,RadixCompactMachine.release;
 apply f_equal,f_equal,RadixCompactOutput.row. Qed.
Lemma bit h:right(RadixCompactHost.native(RadixRAMTrie.hd h))=resolve(RadixResolvePorts.mem h).
Proof. unfold RadixCompactMachine.jobs,RadixCompactMachine.engine,RadixCompactMachine.back,RadixCompactMachine.release;
 apply f_equal,f_equal,RadixCompactOutput.digit. Qed.
Lemma start q lib m rs rr bank out:
 let f:=5+NetBits.width(S b)q in let keep:=@RadixCompactOpenRun.boundary b q lib m rs rr bank in
 @RadixCompactRetire.prepared b unit(sub_term(fun _:unit=>keep)(rename right(@RadixCompactStream.output unit f out)))(st q lib m rs rr bank 4)(st q lib m rs rr bank 5)(st q lib m rs rr bank 6)=
 place back(@RadixCompactVerdict.start b q lib m rs rr bank out).
Proof. intros f keep.
 set(frame:=fun js:term T unit=>@RadixCompactRetire.prepared b unit js(st q lib m rs rr bank 4)(st q lib m rs rr bank 5)(st q lib m rs rr bank 6)).
 change(frame(sub_term(fun _:unit=>keep)(rename right(@RadixCompactStream.output unit f out)))=place back(@RadixCompactVerdict.start b q lib m rs rr bank out)).
 eapply eq_trans with(y:=frame(rename resolve(@RadixFileDemands.stream unit f out))).
 - apply f_equal;eapply eq_trans;[exact(f_equal (sub_term(fun _:unit=>keep))(@RadixCompactStream.encoded T right resolve bit row unit f out))|].
   apply RadixGroundPorts.inert,RadixCompactVerdictGround.emitted.
 - unfold frame,RadixCompactRetire.prepared,RadixCompactVerdict.start;cbn [place rename map RadixCompactRelease.c];rewrite rename_twice;reflexivity. Qed.
(** The parser's original record layout supplies the addressing and width
    invariants of the ordinary checker. All three of its tables come from
    the current file. *)
Lemma maintains w ws lib x m rows ids db xs:
 length ws<2^w->CompactRecords.parse(records(map number ws))=Some lib->scoped_file lib=true->RadixOperandForest.logical x=library_node lib->
 RadixBackendSyntax.width_ok w(@RadixOperandForest.drawing unit x)->xs=RAMLayout.emit 0(library_node lib)[]->
 let f:=5+w in let ts:=RadixOrdinaryNames.trees lib x in RadixInternKeys.valid f m rows->RadixOrdinaryLookup.faithful ts f rows ids->
 RadixOrdinaryLookup.exact_names ts ids->RadixRAMBuild.registered f(RadixOrdinaryRecords.bank f ts)db->
 RadixOrdinaryJobAccess.maintains xs w lib x m rows ids db /\ 2*RadixArgumentLayout.lib_size lib<=2^(3+w).
Proof. intros W Parse Scope Logic Width Em f ts Valid Faith Names Reg;
 pose proof(RadixArgumentLayout.file_legal lib Scope)as Legal;
 assert(N:RadixOrdinaryForest.count x<=length ws)by(unfold RadixOrdinaryForest.count;rewrite Logic,(@RadixOperandRaw.node_count _ _ Parse);apply RadixBackendRelocate.word_bound).
 assert(Fit:2*RadixOrdinaryForest.count x<=2^(3+w))by(change(2*RadixOrdinaryForest.count x<=2*(2*(2*2^w)));lia).
 split;[|unfold RadixOrdinaryForest.count in Fit;now rewrite Logic in Fit].
 split;[exact Logic|];split;[rewrite Logic,Em;now exists []|];split;[exact Legal|];split;[exact Fit|].
 eapply(@RadixOrdinaryJobAccess.tables unit w w lib x m rows ids db);try eassumption;unfold RadixOrdinaryJobAccess.width;lia. Qed.
Lemma summed_jobs u z k q w extra cleanup n:
 u<=k*q*(w+1)+4 -> z<=cleanup*n -> (q+1)*(w+5)<=extra*n -> 1<=n ->
 u+z<=(k*extra+4+cleanup)*n.
Proof. intros U Z Fields Nonempty.
 assert(Small:q*(w+1)<=(q+1)*(w+5))by(apply Nat.mul_le_mono;lia).
 pose proof(Nat.mul_le_mono_l _ _ k(Nat.le_trans _ _ _ Small Fields))as C.
 rewrite <-Nat.mul_assoc in U.
 rewrite !Nat.mul_add_distr_r,<-Nat.mul_assoc;lia. Qed.
Definition rate:=(200*100)*10*RadixCompactRate.field_rate b+4+RadixCompactRetire.release_rate b.
(** Run the physical queue with its six comparison stores. The very same
    queue-construction trace bounds the cells released after its last job.
    Its output order is paired with all typing requests of the parsed file. *)
Lemma file_ok ws g n:let q:=length ws in let w:=NetBits.width(S b)q in
 n=length(concat ws)->Forall(fun x:list bool=>length x=w)ws->RadixBackendScope.accepted false ws=true->@RadixCompactEvents.events b n ws g->
 exists lib m rs rr ids bank reqs out d,
 CompactRecords.parse(records(map number ws))=Some lib /\scoped_file lib=true /\NetWords.regular(Nat.log2_up q)bank /\NetWords.words bank=map NetBits.stream ws++repeat Blank(2^Nat.log2_up q-q) /\
 RadixInternKeys.valid(5+w)m rs /\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode(5+w))(RadixJointBounds.forest lib))rr /\
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode(5+w)(fst z))(RadixSpanBank.sites 0(RadixJointBounds.forest lib)))ids /\size(RadixMasterSocket.launch b q lib m rs rr bank)<=RadixMasterSpace.raw_cap b n /\
 RadixChoiceIndex.valid(5+w)(RadixChoicePresence.lookup(5+w)rs(RadixOperands.file_operands lib)) /\Permutation reqs(ParallelJudgments.requests lib) /\ Forall2(RadixFileDemands.issued(RadixOperands.file_operands lib)(5+w)rs)reqs out /\
 RadixBackendWire.path pos tab g d d(place back(@RadixCompactVerdict.start b q lib m rs rr bank out)) /\d<=rate*(n+2).
Proof. intros q w -> W Good Data;destruct Data as(lib&m&rs&rr&ids&t&a&m'&rs'&rr'&ids'&db&next&packet&Parse&Scope&Reg&Words&Val&Roots&Positions&Mass&Dirs&Logic&Fits&V'&R'&F'&N'&S'&L'&B'&Storage&[Measured[read_d[Read ReadCost]]]&->).
 unfold RadixRAMCompactMeasured.measured in Measured;rewrite Good in Measured;destruct Measured as(lib'&es&raw&hd&cnt&src&env&h&payload&js&ps&items&Parse'&Sc'&Em&Indexed&Cw&Cn&Hw&Hn&Aw&En&Sizes&Matched&Safe&Weight&->&->).
 assert(K:lib'=lib)by congruence;subst lib';pose proof(@maintains w ws lib a m' rs' ids' db _ (@RadixMasterRaw.width_fits b q)Parse Scope Logic Fits Em V' F' N' S')as[Live Room].
 set(empty:=@RadixCompactHostWords.word unit []);set(mark:=@RadixCompactRetire.mm unit);set(keep:=@RadixCompactOpenRun.boundary b q lib m rs rr t);set(sub:=fun _:unit=>keep).
 set(mw:=@RadixCompactHostWords.word unit);set(mt:=@RadixCompactHostWords.store unit).
 destruct(@RadixCompactIssued.execute b es lib a w m' rs' ids' db raw src hd ps m rs ids cnt Em Scope Live Indexed Room Val Positions Cw Cn unit empty(mt env)(mw h)mark(mw payload) js q Matched Sizes Safe Weight(var tt))as[out[u[Queue[Order[Issued QC]]]]].
 pose proof(@RadixPortUnion.grafted _ _ unit unit right sub RadixCompactHost.pos pos(RadixCompactHost.table b)tab (@RadixCompactRetire.pol_jobs b)(@RadixCompactMachine.backend_hit b)_ _ _ _ Queue)as Running.
 destruct(@RadixCompactRetire.prepared_retire b unit ws t lib a m rs rr m' rs' rr' db next raw src hd env cnt h payload js read_d
 (sub_term sub(rename right(@RadixCompactStream.output unit(5+w)out)))(st q lib m rs rr t 4)(st q lib m rs rr t 5)(st q lib m rs rr t 6) W Reg Words Read ReadCost Storage Mass)as[z[Free ZC]].
 exists lib,m,rs,rr,ids,t,(rev(RadixCompactRowOrder.file_post lib)),out,(u+z);repeat first[assumption|split;[assumption|]];split.
 - eapply RadixBackendWire.link.
   + unfold RadixCompactBoot.mounted;unfold RadixCompactBoot.queue_port;cbv zeta;rewrite RadixCompactAssets.opened;exact Running.
   + unfold RadixCompactIssued.emitted;rewrite RadixCompactRetire.live with(past:=st q lib m rs rr t 4)(front:=st q lib m rs rr t 5)(saved:=st q lib m rs rr t 6) by reflexivity.
     rewrite <-start;exact Free.
 - pose proof(@RadixCompactRetire.serial_rate b ws W)as RC;pose proof(@RadixCompactRate.fields b q)as Base.
   assert(N:length(concat ws)=Serial.bits(S b)q)by(apply length_uniform,W).
   rewrite <-N in Base;fold q w in ZC,RC,Base.
   unfold rate;eapply summed_jobs;[exact QC|eapply Nat.le_trans;[exact ZC|exact RC]|exact Base|lia]. Qed.
End Checked.
Print Assumptions file_ok.
