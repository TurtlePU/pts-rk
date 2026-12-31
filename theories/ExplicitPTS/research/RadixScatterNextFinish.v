From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion NetPortDiscipline Serial RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require Import RadixScatterNextMaster.
From PTSrk.ExplicitPTS.research Require RadixScatterNextMasterStart RadixScatterNextMasterJob RadixScatterNextSchedule RadixScatterNextParallel RadixScatterNextLinearTrace RadixPorts RadixDriveRules RadixLevelHost RadixLevelDriver RadixStoredLevel RadixLevelGather RadixCatalogCost RadixCatalog RadixScatterNextInputs RadixPaddedGather RadixWork RadixOperands.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module J:=RadixScatterNextMasterJob. Module P:=RadixScatterNextParallel. Module S:=RadixScatterNextSchedule. Module U:=RadixScatterNextLinearTrace.
Local Abbreviation run:=(U.line positive table).
Definition native_program (aw rw:nat) {X:Set}(bs:list RadixLevelDriver.batch):term symbol X:=
 rename native(RadixLevelDriver.program aw rw bs).
Lemma clear_mask {X:Set} bs(tasks pkg o:term symbol X):
 run(equation(word bs)(c Clear[tasks;pkg;o]))(S(length bs))
    (equation tasks(c Spawn[pkg;z;o])).
Proof. induction bs;[apply U.once;reflexivity|eapply U.fire;[destruct a;reflexivity|exact IHbs]]. Qed.
Lemma pending_jobs q ts ww {X:Set}start k:forall tail,RadixScatterNextMasterStart.pending (RadixScatterNextInputs.field_for_words q) start k (S.pkg q ts ww)(@S.jobs q ts ww X tail)=S.jobs q ts ww(rev(seq start k)++tail).
Proof. revert start;induction k;intros i tail;[reflexivity|cbn [RadixScatterNextMasterStart.pending seq rev];rewrite <-app_assoc;cbn [List.app];exact(IHk(S i)(i::tail))]. Qed.
Definition entry {X:Set} f n vs ww(o:term symbol X):=equation(J.source f n vs ww)(node(Old(D.Ctl D.Begin))[c Begin[o]]).
Definition result {X:Set} aw rw bs(pkg o:term symbol X):=equation(c Compiled[native_program aw rw bs;pkg])o.
Definition batch_list ts f:=map(fun j=>RadixStoredLevel.batch ts j f)(seq 0(RadixCatalog.exponent ts)).
Module F:=RadixScatterNextMasterStart.
Section Build.
Variables (b q:nat)(ts:list ClosedTarget.tree)(ww:list bool).
Local Abbreviation f:=(RadixScatterNextInputs.field_for_words q).
Local Abbreviation rw:=(RadixCatalogCost.field_bits b q).
Local Abbreviation aw:=(RadixLevelGather.aw f).
Local Abbreviation cap:=(length(RadixCatalog.catalog_bank ts)).
Local Abbreviation vs:=(RadixCatalog.padded_atlas ts).
Local Abbreviation Jn:=(RadixCatalog.exponent ts).
Local Abbreviation js:=(rev(seq 0 Jn)).
Local Abbreviation e:=(NetBits.exponent q).
Local Abbreviation n:=(Serial.bits b q).
(** The job list is built in reverse. Unwinding one Wrap per result
    restores the original order before passing the program to Close. *)
Lemma finish_pending {X:Set} ls (o:term symbol X):forall bs,
 run(equation(native_program aw rw bs)(S.pending b q ts ww ls o))(S(length ls))
    (result aw rw(rev(map(fun j=>RadixStoredLevel.batch ts j f)ls)++bs)(S.pkg q ts ww)o).
Proof.
 induction ls as[|j ls IH];intro bs.
 - apply U.once;destruct bs;reflexivity.
 - cbn [map rev length];rewrite <-app_assoc;cbn [List.app].
   eapply U.fire;[|apply (IH (RadixStoredLevel.batch ts j f::bs))].
   destruct bs;reflexivity.
Qed.
Lemma wash {X:Set}(o:term symbol X):run(S.returned b q ts ww js z o)(1+S(length js))
 (result aw rw(batch_list ts f)(S.pkg q ts ww)o).
Proof.
 pose proof(@finish_pending X js o [])as F.
 rewrite app_nil_r,map_rev,rev_involutive in F.
 eapply U.fire;[reflexivity|exact F].
Qed.
Lemma open_plan {X:Set}(o:term symbol X):Jn<=f->
 P.trail positive table(F.complete f 0 Jn(J.source f cap vs ww)z(c Begin[o]))
   (1+S f)(1+S f)(S.spawn q ts ww js z o).
Proof.
 intro Fit;unfold F.complete;rewrite Nat.add_0_l;change (F.pending f 0 Jn (J.source f cap vs ww) z) with (F.pending f 0 Jn(S.pkg q ts ww)(@S.jobs q ts ww X [])).
 rewrite pending_jobs,app_nil_r.
 pose proof (@clear_mask X (D.mask Jn f)(S.jobs q ts ww js)(S.pkg q ts ww)o)as Clear.
 rewrite I.mask_len in Clear by exact Fit.
 eapply P.append;[apply P.one_closed;reflexivity|apply U.unary,Clear].
Qed.
Lemma guarded_levels {X:Set}(o:term symbol X):0<b->RadixCatalog.operands_size ts<=q->length ww=NetBits.width b q->
 exists d w,P.trail positive table(entry f cap vs ww o)d w(result aw rw(batch_list ts f)(S.pkg q ts ww)o) /\
 d<=(70*100*100)*(b+5)*(n+1) /\ w<=(70*100*100)*(b+5)*(n+1)*Nat.log2_up(n+2).
Proof. intros B0 Fit WW.
 destruct(@F.guard_serial X ts q b ww(c Begin[o])Fit B0 WW)as[di[wi[Dist[DI WI]]]].
 assert(JE:Jn<=e)by(unfold RadixCatalog.exponent,NetBits.exponent;apply Nat.log2_up_le_mono;lia).
 assert(JF:Jn<=f)by(unfold RadixScatterNextInputs.field_for_words;lia).
 assert(Valid:Forall(fun j=>j<Jn)js)by(apply Forall_rev,Forall_forall;intros j E;apply in_seq in E;lia).
 destruct(@S.staggered b q ts ww B0 Fit WW js Valid X z o)as[dm[wm[Middle[DM WM]]]].
 exists(di+((1+S f)+(dm+(1+S(length js))))),(wi+((1+S f)+(wm+(1+S(length js)))));split.
 - eapply P.append;[exact Dist|]. eapply P.append;[apply open_plan,JF|].
   eapply P.append;[exact Middle|apply U.unary,wash].
 - pose proof(@I.catalog_scalars ts q 0 Fit)as[EP [Eq [F0 _]]];pose proof(@RadixWork.word_count_le_bits b q B0)as Q;pose proof(@RadixWork.serial_padding b q B0)as Pad.
   assert(HL:1<=Nat.log2_up(n+2))by(change(Nat.log2_up 2<=Nat.log2_up(n+2));apply Nat.log2_up_le_mono;lia).
   assert(JL:Jn<=Nat.log2_up(n+2))by(unfold RadixCatalog.exponent;apply Nat.log2_up_le_mono;lia).
   assert(JN:length js=Jn)by(rewrite length_rev,length_seq;reflexivity).
   rewrite JN in DM |- *.
   assert(Time:J.span q(length ww)<=(60*100*100)*(b+3)*(n+1)).
   { unfold J.span;rewrite WW;unfold NetBits.width;clear -Pad EP Q B0;nia. }
   assert(Work:forall j,S.cost q ts ww j<=((480*100)+2*b+7)*(n+1)).
   { intro j;unfold S.cost,I.level_charge;pose proof(@I.prep_one ts q j(length ww)Fit)as Pre;pose proof(@I.P.one_bound ts q j Fit)as Bound.
     assert(Width:length ww=b*e)by(apply WW).
     assert(Wb:b*e<=b*(2*(n+1)))by(apply Nat.mul_le_mono_l;eapply Nat.le_trans;[|exact Pad];nia).
     clear -Pad Pre Bound Wb Width;nia. }
   assert(Sum:forall ls,S.costs q ts ww ls<=length ls*(((480*100)+2*b+7)*(n+1))).
   { induction ls;[reflexivity|change(S.cost q ts ww a+S.costs q ts ww ls<=(((480*100)+2*b+7)*(n+1))+length ls*(((480*100)+2*b+7)*(n+1)));apply Nat.add_le_mono;auto]. }
   pose proof(Sum js)as W0;rewrite JN in W0;assert(W1:Jn*(((480*100)+2*b+7)*(n+1))<=Nat.log2_up(n+2)*(((480*100)+2*b+7)*(n+1)))by(apply Nat.mul_le_mono_r,JL).
   split.
   + clear -DI DM Time JE Pad EP Q Eq;unfold RadixScatterNextInputs.field_for_words;lia.
   + assert(HH:(1+S f)+(1+(1+S Jn))<=60*(n+1))by(unfold RadixScatterNextInputs.field_for_words;lia).
     assert(Base:60*(n+1)<=60*(n+1)*Nat.log2_up(n+2))by(replace (60*(n+1)) with (60*(n+1)*1) at 1 by lia;apply Nat.mul_le_mono_l,HL).
     set(ell:=Nat.log2_up(n+2))in *;set(a:=n+1)in *;clear -WI WM W0 W1 HH Base;nia. Qed.
Lemma make_levels {X:Set}(o:term symbol X):0<b->RadixCatalog.operands_size ts<=q->length ww=NetBits.width b q->
 exists d w,path positive table(entry f cap vs ww o)d w(result aw rw(batch_list ts f)(S.pkg q ts ww)o) /\
 d<=(70*100*100)*(b+5)*(n+1) /\ w<=(70*100*100)*(b+5)*(n+1)*Nat.log2_up(n+2).
Proof. intros B0 Fit WW;destruct(@guarded_levels X o B0 Fit WW)as[d[w[R Bounds]]];exists d,w;split;[apply P.actual,R|exact Bounds]. Qed.
End Build.
Theorem guarded_program {X:Set} b ws lib ww(o:term symbol X):parse(records ws)=Some lib->0<b->length ww=NetBits.width b(length ws)->
 let q:=length ws in let ts:=RadixOperands.file_operands lib in let f:=RadixScatterNextInputs.field_for_words q in let n:=Serial.bits b q in
 exists d w,P.trail positive table(entry f(length(RadixCatalog.catalog_bank ts))(RadixCatalog.padded_atlas ts)ww o)d w
 (result(RadixLevelGather.aw f)(RadixCatalogCost.field_bits b q)(batch_list ts f)(S.pkg q ts ww)o) /\
 d<=(70*100*100)*(b+5)*(n+1) /\w<=(70*100*100)*(b+5)*(n+1)*Nat.log2_up(n+2).
Proof. intros Parse B0 WW q ts f n;apply guarded_levels;auto;pose proof(RadixOperands.file_operand_budget lib)as F0;pose proof(parse_storage _ _ Parse)as Raw;unfold records in Raw;rewrite length_map,length_seq in Raw;unfold ts,q;assert(length ws/4<=length ws)by(apply Nat.Div0.div_le_upper_bound;lia);lia. Qed.
Theorem serial_program {X:Set} b ws lib ww(o:term symbol X):parse(records ws)=Some lib->0<b->length ww=NetBits.width b(length ws)->
 let q:=length ws in let ts:=RadixOperands.file_operands lib in let f:=RadixScatterNextInputs.field_for_words q in let n:=Serial.bits b q in
 exists d w,path positive table(entry f(length(RadixCatalog.catalog_bank ts))(RadixCatalog.padded_atlas ts)ww o)d w
 (result(RadixLevelGather.aw f)(RadixCatalogCost.field_bits b q)(batch_list ts f)(S.pkg q ts ww)o) /\
 d<=(70*100*100)*(b+5)*(n+1) /\w<=(70*100*100)*(b+5)*(n+1)*Nat.log2_up(n+2).
Proof. intros Parse B0 WW q ts f n;destruct(@guarded_program X b ws lib ww o Parse B0 WW)as[d[w[R Bounds]]];exists d,w;split;[apply P.actual,R|exact Bounds]. Qed.
Print Assumptions guarded_program.
Print Assumptions make_levels.
Print Assumptions serial_program.
