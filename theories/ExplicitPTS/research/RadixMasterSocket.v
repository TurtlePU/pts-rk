From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMNames Intervals CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixMasterFeed.
From PTSrk.ExplicitPTS.research Require RadixMasterHeader RadixSerialCatalogBank RadixAtlasFlow RadixAtlasFields.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Socket.
Variable b:nat.
Local Abbreviation lab:=(label b).
Local Abbreviation u:=(term RadixPoolHost.label unit).
Definition draw(t:term RadixAtlasPorts.label u):term lab unit:=rename (@Front b)(sub_term RadixSerialCatalogBank.sub(rename RadixSerialCatalogPorts.inst t)).
Definition forest(hold:term RadixAtlasPorts.label u)(t:term RadixForestPorts.label unit):=draw(sub_term(fun _:unit=>hold)(rename RadixAtlasPorts.inst t)).
Definition sortword {A:Set} bs:=rename RadixForestPorts.Bundle(@RadixBundleRun.word A bs).
Lemma field_ hold bs:forest hold(sortword bs)=rename(@RadixMasterHeader.froms b)(RadixPorts.bits bs).
Proof. induction bs;[reflexivity|]. change(node(RadixMasterHeader.froms b(RadixPorts.Digit a))[forest hold(sortword bs)]=
 node(RadixMasterHeader.froms b(RadixPorts.Digit a))[rename(@RadixMasterHeader.froms b)(RadixPorts.bits bs)]);now rewrite IHbs. Qed.
Lemma view_ hold f xs:forest hold(rename RadixForestPorts.Bundle(RadixBundleRun.view f xs))=
 rename(@RadixMasterHeader.froms b)(RadixScatterNextAtlasStream.view_wire f xs).
Proof. induction xs as[|[s len] rest IH];[reflexivity|].
 lazymatch goal with |- _ = ?rhs => change(node(RadixMasterHeader.froms b RadixPorts.Branch)[node(RadixMasterHeader.froms b RadixPorts.Single)[
 forest hold(sortword(digits f s));forest hold(sortword(digits f len))];forest hold(rename RadixForestPorts.Bundle(RadixBundleRun.view f rest))]=rhs)end;
 rewrite !field_,IH;reflexivity. Qed.
Lemma atlas_ hold f xs:forest hold(RadixForestRun.atlas f xs)=RadixMasterHeader.from_atlas b f xs.
Proof. induction xs;[reflexivity|]. lazymatch goal with |- _ = ?rhs => change(node(RadixMasterHeader.froms b RadixPorts.Branch)
 [forest hold(rename RadixForestPorts.Bundle(RadixBundleRun.view f a));forest hold(RadixForestRun.atlas f xs)]=rhs)end;rewrite view_,IHxs;reflexivity. Qed.
Lemma original bs:draw(rename RadixAtlasPorts.Old(@RadixSliceFlow.word u RadixPositionPorts.Dir bs))=RadixMasterHeader.original b bs.
Proof. induction bs;[reflexivity|]. lazymatch goal with |- _ = ?rhs => change(node(@Front b(dir(RadixPositionPorts.Bit RadixPositionPorts.Dir a)))[draw(rename RadixAtlasPorts.Old(@RadixSliceFlow.word u RadixPositionPorts.Dir bs))]=rhs)end;rewrite IHbs;reflexivity. Qed.
Definition retained k lib m rs rr t:=@RadixAtlasFlow.retained u k lib false m rs rr (var(RadixPoolRaw.marks 0))(var(RadixPoolRaw.bank t))(var(RadixPoolFlow.saved k lib(var tt))).
Definition holding k lib m rs rr t:=@RadixSliceFlow.keep0 u k lib false m rs rr(var(RadixPoolRaw.marks 0))(var(RadixPoolRaw.bank t))(var(RadixPoolFlow.saved k lib(var tt))).
Definition parked k lib m rs rr t:=draw(rename RadixAtlasPorts.Old(@RadixSliceFlow.packed u k lib false m rs rr(var(RadixPoolRaw.marks 0))(var(RadixPoolRaw.bank t))(var(RadixPoolFlow.saved k lib(var tt))))).
Definition operand_stream k lib m rs rr t:=draw(RadixAtlasEncoding.draw(holding k lib m rs rr t)
 (RadixSliceRun.words(RadixSliceForest.operand_words(S(S k))(RadixOperands.file_operands lib)))).
Definition keep k lib m rs rr t:=let f:=S(S k)in let os:=RadixOperands.file_operands lib in let pin:=RadixCatalog.operands_size os in
 let a:=RadixArgumentLayout.total(RadixJointInput.args lib)in let hold:=holding k lib m rs rr t in let ret:=retained k lib m rs rr t in
 RadixMasterHeader.kept(forest ret(RadixForestCatalog.dirs f rs pin(RadixCatalog.located 0 os)(RadixForestPorts.c RadixForestPorts.Empty[])))
 (forest ret(RadixForestRun.field f pin))(forest ret(RadixForestRun.field f 0))(forest ret(RadixForestRun.field f(RadixCapacity.cap pin)))
 (operand_stream k lib m rs rr t)(draw(RadixAtlasEncoding.draw hold(RadixSliceRun.rows f(RadixSliceRun.occurrences(RadixSliceForest.owned(RadixClassGroups.name f rs)AdaptiveMarker.marker pin)))))
 (draw(RadixAtlasEncoding.draw hold(RadixSliceRun.field f a)))(draw(RadixAtlasEncoding.draw hold(RadixSliceRun.field f(a+pin+1))))(parked k lib m rs rr t).
Definition launch q lib m rs rr t:=let e:=NetBits.exponent q in let w:=NetBits.width(S b)q in let k:=S(S(S w))in let F:=6+2*e in
 let os:=RadixOperands.file_operands lib in let a:=RadixArgumentLayout.total(RadixJointInput.args lib)in
 RadixMasterHeader.launched F(RadixCatalog.padded_atlas os)(RadixCatalog.operands_size os)(repeat false w)
 (RadixMasterHeader.blank b F)(RadixMasterHeader.blank b(w+4*e))(RadixMasterHeader.original b(digits k a))(keep k lib m rs rr t).
Lemma linear_charge q w e f F pin vs d:0<e->e<=w->pin<=q->SparseViewNames.piece_count vs<=6*pin->length vs<=6*pin->
 f=w+5->F=6+2*e->d<=(6*F+2*f+11)*SparseViewNames.piece_count vs+4*length vs+3*F+f+2*w+15->d<=500*(q+1)*(w+5).
Proof. intros;nia. Qed.
Theorem connect q lib m rs rr t:
 let w:=NetBits.width(S b)q in let k:=S(S(S w))in let os:=RadixOperands.file_operands lib in
 RadixCatalog.operands_size os<=q->q<2^w->exists d,RadixBackendWire.path (@pos b)(@table b)
 (place (@Front b)(RadixSerialCatalogBank.output k lib m rs rr t))d d(launch q lib m rs rr t) /\ d<=500*(q+1)*(w+5).
Proof. intros w k os Budget Q;set(f:=S(S k));set(pin:=RadixCatalog.operands_size os);set(vs:=RadixCatalog.padded_atlas os).
 set(a:=RadixArgumentLayout.total(RadixJointInput.args lib));set(ret:=retained k lib m rs rr t);set(hold:=holding k lib m rs rr t).
 set(dirs:=forest ret(RadixForestCatalog.dirs f rs pin(RadixCatalog.located 0 os)(RadixForestPorts.c RadixForestPorts.Empty[]))).
 set(ix:=forest ret(RadixForestRun.field f pin));set(zero:=forest ret(RadixForestRun.field f 0));set(cap:=forest ret(RadixForestRun.field f(RadixCapacity.cap pin))).
 set(words:=operand_stream k lib m rs rr t);set(marker:=draw(RadixAtlasEncoding.draw hold(RadixSliceRun.rows f(RadixSliceRun.occurrences(RadixSliceForest.owned(RadixClassGroups.name f rs)AdaptiveMarker.marker pin))))).
 set(lo:=draw(RadixAtlasEncoding.draw hold(RadixSliceRun.field f a)));set(hi:=draw(RadixAtlasEncoding.draw hold(RadixSliceRun.field f(a+pin+1))));set(sv:=parked k lib m rs rr t).
 assert(Socket:place (@Front b)(RadixSerialCatalogBank.output k lib m rs rr t)=
 RadixMasterHeader.receive f vs(digits k a)pin dirs ix zero cap words marker lo hi sv).
 { unfold RadixMasterHeader.receive;lazymatch goal with |- _ = ?rhs =>
 change(equation(node(@Front b(RadixSerialCatalogPorts.Back(RadixAtlasPorts.Forest(RadixForestPorts.C RadixForestPorts.Done))))[
 forest ret(RadixForestRun.atlas f vs);dirs;ix;forest ret(sortword(digits f(length(RadixCatalog.catalog_bank os))));zero;cap])
 (node(@Front b(RadixSerialCatalogPorts.Back(RadixAtlasPorts.C RadixAtlasPorts.Park)))[words;marker;lo;hi;draw(rename RadixAtlasPorts.Old(@RadixSliceFlow.word u RadixPositionPorts.Dir(digits k a)));sv])=rhs)end;
 rewrite atlas_,field_,RadixPaddedGather.data_length,original;reflexivity. }
 assert(Size:length(digits k a)=3+w)by(rewrite digits_length;reflexivity).
 assert(Cap:RadixCapacity.cap pin<2^f)by(apply(@RadixAtlasFields.serial_cap q os w Budget Q)).
 pose proof(RadixCatalogGeometry.cap_covers pin)as Cov;assert(Pin:S pin<2^f).
 { unfold f,k;cbn[Nat.pow];unfold pin;lia. }
 destruct(@RadixMasterHeader.header b unit q f vs(digits k a)pin dirs ix zero cap words marker lo hi sv Size Pin (@RadixAtlasFields.fits f os Cap))as[d[P C0]];
 exists d;split;[rewrite Socket;exact P|].
 apply(@linear_charge q w (NetBits.exponent q) f (6+2*NetBits.exponent q) pin vs d);[apply NetBits.exponent_pos|unfold w,NetBits.width;nia|exact Budget|apply RadixCatalog.atlas_piece_budget|
 apply(proj1(RadixPaddedGather.catalog_limits os))|unfold f,k;lia|reflexivity|exact C0]. Qed.
End Socket.
Print Assumptions connect.
