From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RecordCodec RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixIndexHost RadixIndexWiring RadixIndexSource RadixMasterSpace RadixSerialOrdinaryGeometry.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Serial.
Variable b:nat.
Local Abbreviation T:=(RadixIndexHost.label b).
Local Abbreviation j:=(@RadixIndexHost.source b).
Local Abbreviation i:=(@RadixIndexHost.master b).
Local Abbreviation socket:=(@RadixIndexHost.socket b).
Local Abbreviation pos:=(@RadixIndexHost.pos b).
Local Abbreviation table:=(@RadixIndexHost.table b).
Local Abbreviation wire:=(term T unit).
Definition retained q lib m rs rr bank:list wire:=let w:=NetBits.width(S b)q in let k:=S(S(S w))in let e:=NetBits.exponent q in
 let f:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits(S b)q in let os:=RadixOperands.file_operands lib in
 [rename i(RadixScatterNextFinish.native_program(RadixLevelGather.aw f)rw(RadixScatterNextFinish.batch_list os f));
 rename i(RadixScatterNextMasterJob.source f(length(RadixCatalog.catalog_bank os))(RadixCatalog.padded_atlas os)(repeat false w));
 rename j(RadixMasterHeader.blank b f);rename j(RadixMasterHeader.blank b(w+4*e));rename j(RadixMasterHeader.original b(digits k(RadixArgumentLayout.total(RadixJointInput.args lib))))]++
 match RadixMasterSocket.keep b k lib m rs rr bank with node _ (_::ix::_::rest)=>map(rename j)(ix::rest)|_=>[]end.
Lemma raw_agrees d:j(RadixIndexSource.from_forest b(RadixChoiceSource.forest d))=RadixIndexWiring.choice socket(RadixChoicePorts.Raw d).
Proof. destruct d;try destruct k;reflexivity. Qed.
Lemma open_resources(prog pkg Fw rw orig dirs ix zero cap tokens marker lo hi saved:wire):
 RadixBackendWire.path pos table(equation(node(i(RadixScatterNextMaster.Ctl RadixScatterNextMaster.Compiled))[prog;pkg])
 (node(j(@RadixMasterFeed.C b RadixMasterFeed.Run))[Fw;rw;orig;node(j(@RadixMasterFeed.C b RadixMasterFeed.Held))[dirs;ix;zero;cap;tokens;marker;lo;hi;saved]]))2 2
 (equation(RadixIndexWiring.c socket RadixIndexSocket.Resources[prog;pkg;Fw;rw;orig;dirs;ix;zero;cap;tokens;marker;lo;hi;saved])(RadixIndexWiring.c socket RadixIndexSocket.Advance[])).
Proof. eapply RadixBackendWire.step with(v:=1)(w:=1);[apply RadixBackendWire.firing;reflexivity|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]. Qed.
Theorem attached q lib m rs rr bank:let w:=NetBits.width(S b)q in let k:=S(S(S w))in let f:=S(S k)in let os:=RadixOperands.file_operands lib in
 RadixBackendWire.path pos table(@RadixMasterCompile.compiled T b j i q lib m rs rr bank)2 2
 (RadixIndexWiring.input socket(retained q lib m rs rr bank)f(RadixChoicePresence.full f rs os)).
Proof. intros w k f os;set(h:=RadixMasterSocket.retained k lib m rs rr bank).
 pose proof(@RadixIndexSource.directory b T j (RadixIndexWiring.choice socket) raw_agrees h f rs (RadixCatalog.operands_size os)(RadixCatalog.located 0 os))as D.
 pose proof(@RadixIndexSource.field b T j (RadixIndexWiring.choice socket) raw_agrees h f 0)as Z.
 change(rename j(RadixMasterSocket.forest b h(RadixForestCatalog.dirs f rs(RadixCatalog.operands_size os)(RadixCatalog.located 0 os)(RadixForestPorts.c RadixForestPorts.Empty[])))=RadixIndexWiring.dirs socket f(RadixChoicePresence.full f rs os))in D.
 change(rename j(RadixMasterSocket.forest b h(RadixForestRun.field f 0))=RadixIndexWiring.field socket f 0)in Z.
 unfold RadixIndexWiring.input;cbv zeta;rewrite <-D,<-Z;apply open_resources. Qed.
Definition indexed q lib m rs rr bank:=let f:=5+NetBits.width(S b)q in RadixIndexWiring.result socket(retained q lib m rs rr bank)f(RadixChoicePresence.full f rs(RadixOperands.file_operands lib)).
Theorem connected ws lib m rs rr ids bank:let q:=length ws in let w:=NetBits.width(S b)q in let f:=5+w in let ts:=RadixJointBounds.forest lib in
 Forall(fun x:list bool=>length x=w)ws->RadixBackendScope.accepted false ws=true->
 NetWords.regular(Nat.log2_up q)bank->NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up q-q)->
 CompactRecords.parse(records(map number ws))=Some lib->scoped_file lib=true->RadixInternKeys.valid f m rs->
 Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr->Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 exists d,RadixBackendWire.path pos table(@RadixMasterCompile.compiled T b j i q lib m rs rr bank)d d(indexed q lib m rs rr bank) /\
 RadixChoiceIndex.valid f(RadixChoicePresence.lookup f rs(RadixOperands.file_operands lib)) /\d<=80*(q+1)*f.
Proof. intros q w f ts Width OK Reg Contents Parse Scope V Roots Names;set(os:=RadixOperands.file_operands lib);set(xs:=RadixChoicePresence.full f rs os).
 destruct(@RadixSerialOrdinaryGeometry.file b ws lib m rs rr ids bank Width OK Reg Contents Parse Scope V Roots Names)as[Adm[_[Room[L[Mass Space]]]]];fold f os xs q in Adm,Room,L,Mass,Space.
 pose proof(proj1(@RadixChoiceGeometry.table_valid f m rs (RadixCatalog.operands_size os)(RadixCapacity.cap(RadixCatalog.operands_size os))(RadixCatalog.located 0 os)V Adm))as Valid.
 change(length xs<=q)in L;change(RadixChoiceBuild.mass xs<=2*q)in Mass;change(2*q+1<2^f)in Space.
 assert(X:length xs<2^f)by lia;assert(Y:RadixChoiceBuild.mass xs<2^f)by lia;assert(F:1<2^f)by lia.
 destruct(@RadixIndexWiring.build T socket pos table (@RadixIndexHost.socket_pol b)(@RadixIndexHost.socket_hit b)(retained q lib m rs rr bank) f xs Valid X Y F)as[d[P[B D]]].
 exists(2+d);split;[eapply RadixBackendWire.link;[apply attached|exact P]|split;[exact B|]].
 pose proof(Nat.mul_le_mono_l _ _ (16*f+20)Mass);pose proof(Nat.mul_le_mono_l _ _ (5*f+13)L);assert(5<=f)by(unfold f;lia);nia. Qed.
End Serial.
Print Assumptions connected.
