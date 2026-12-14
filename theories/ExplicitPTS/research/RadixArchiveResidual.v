From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector Serial RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixArchiveMass RadixArchiveFields RadixFinalMeet RadixParkSource.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Release.
Variable b:nat.
Local Abbreviation T:=(RadixFinalPorts.label b).
Local Abbreviation old:=(@RadixParkHost.old b).
Local Abbreviation j:=(@RadixFinalPorts.source b).
Local Abbreviation park:=(@RadixParkHost.park b).
Local Abbreviation p:=(@RadixArchiveFields.pack b).
Local Abbreviation child:=RadixArchiveFields.child.
Local Abbreviation w q:=(NetBits.width(S b)q).
Local Abbreviation k q:=(S(S(S(w q)))).
Local Abbreviation own:=(RadixPositiveErase.owned (@RadixFinalPorts.pos b)(@RadixFinalPorts.aux b)4).
Definition assoc q lib m rs rr bank:=let stored:=RadixArchiveFields.st b q lib m rs rr bank in rename j(child 1(child 2(child 9 stored))).
Definition nil_:term T unit:=node(RadixParkHost.loc b RadixParkPorts.MemEnd)[].
Definition residual q lib m rs rr bank:=p(RadixArchiveFields.archive b q lib m rs rr bank)(p(assoc q lib m rs rr bank)nil_).
Lemma selected q lib m rs rr bank:let data:=RadixArchiveFields.data b q lib m rs rr bank in
 child 1(child 2(child 9(RadixArchiveFields.slot data 11)))=assoc q lib m rs rr bank.
Proof. unfold assoc,RadixArchiveFields.data;cbv zeta;rewrite RadixArchiveFields.mapped_slot,!RadixArchiveFields.mapped_child;
 unfold RadixIndexSerial.retained,RadixArchiveFields.slot,RadixMasterSocket.keep,RadixMasterHeader.kept,RadixMasterFeed.c;cbv zeta;cbn[nth app map];
 rewrite !RadixArchiveFields.mapped_child,!rename_twice;reflexivity. Qed.
Lemma complete q lib m rs rr bank:let d:=@RadixParkSource.source b(RadixParkSource.data b q lib m rs rr bank) in let f:=5+w q in let rows:=RadixParkSource.viewdb b q lib rs in
 let s:=fun x=>old(@RadixFinalPorts.Old b(@RadixIndexHost.socket b x))in
 rename old(residual q lib m rs rr bank)=
 RadixParkOpen.pair park(RadixParkOpen.archive park d(RadixIndexWiring.field s f(length rows))(RadixIndexWiring.field s f(RadixChoiceBuild.mass rows)))
 (RadixParkOpen.pair park(RadixParkOpen.assoc d)(RadixParkOpen.s park RadixParkPorts.MemEnd[])).
Proof. intros d f rows s;unfold residual;lazymatch goal with |- _ = ?rhs => change(RadixParkOpen.pair park(rename old(RadixArchiveFields.archive b q lib m rs rr bank))(RadixParkOpen.pair park(rename old(assoc q lib m rs rr bank))(RadixParkOpen.s park RadixParkPorts.MemEnd[]))=rhs)end.
 rewrite RadixArchiveFields.actual;f_equal;f_equal;rewrite <-selected;unfold d;rewrite RadixArchiveFields.placed_data.
 change(rename old(child 1(child 2(child 9(RadixArchiveFields.slot(RadixArchiveFields.data b q lib m rs rr bank)11))))=
 child 1(child 2(child 9(RadixArchiveFields.slot(map(rename old)(RadixArchiveFields.data b q lib m rs rr bank))11)))).
 now rewrite RadixArchiveFields.mapped_slot,!RadixArchiveFields.mapped_child. Qed.
Lemma assoc_positive q lib m rs rr bank:own(assoc q lib m rs rr bank)=true.
Proof. change(own(rename j(rename(@RadixMasterFeed.Front b)(rename RadixSerialCatalogBank.pool(@RadixPoolSteps.amap unit(k q)(RadixPoolDirectory.list_for lib)))))=true).
 unfold RadixPoolSteps.amap;rewrite !rename_twice;eapply(@RadixStoreErase.lift _ _ _ _ RadixPositionPorts.pos _ RadixPositionPorts.aux);[intros;reflexivity|intros;reflexivity|apply RadixParkGarbage.directory]. Qed.
Theorem positive q lib m rs rr bank:own(residual q lib m rs rr bank)=true.
Proof. apply RadixArchiveFields.pair_clean;[apply RadixArchiveFields.positive|apply RadixArchiveFields.pair_clean;[apply assoc_positive|apply RadixStoreErase.leaf;reflexivity]]. Qed.
Lemma assoc_bound q lib m rs rr bank:agents(assoc q lib m rs rr bank)<=size(RadixMasterSocket.launch b q lib m rs rr bank).
Proof. unfold assoc;rewrite count_ports;do 3(eapply Nat.le_trans;[apply RadixArchiveMass.child_mass|]);apply RadixArchiveMass.st_mass. Qed.
Theorem catalog:exists C,forall q lib m rs rr bank,
 let f:=5+w q in let os:=RadixOperands.file_operands lib in let pin:=RadixCatalog.operands_size os in let n:=Serial.bits(S b)q in let rows:=RadixChoicePresence.full f rs os in let db:=RadixChoicePresence.db f rows in
 RadixInternKeys.valid f m rs->Forall(RadixForestCatalog.admissible f rs(RadixCapacity.cap pin))(RadixCatalog.located 0 os)->pin<=q->
 size(RadixMasterSocket.launch b q lib m rs rr bank)<=RadixMasterSpace.raw_cap b n->RadixChoiceBuild.mass rows<=2*q->
 @RadixFinalMeet.mass b unit f(fst db)(snd db)(RadixClassGroups.name f rs AdaptiveMarker.marker)(residual q lib m rs rr bank)<=C*(n+1).
Proof. destruct(@RadixArchiveMass.catalog b)as[K Prior];set(R:=(24+S b)*(13*2800+5000*(S b)+4000));exists(K+b+14+2*R).
 intros q lib m rs rr bank f os pin n rows db V Adm Pin Cap W;pose proof(@Prior q lib m rs rr bank V Adm Pin Cap W)as A;fold f os rows db n in A.
 pose proof(@assoc_bound q lib m rs rr bank)as Assoc;assert(X:agents(assoc q lib m rs rr bank)<=(b+10+2*R)*(n+1)).
 { eapply Nat.le_trans;[exact Assoc|];unfold RadixMasterSpace.raw_cap in Cap;rewrite Nat.mul_assoc in Cap;fold R in Cap;clear -Cap;clearbody n R;nia. }
 rewrite RadixFinalMeet.masses in A|-*;unfold residual;rewrite !RadixArchiveMass.pack_size;change(agents nil_)with 1.
 clear -A X;clearbody n R;rewrite !Nat.mul_add_distr_r;lia. Qed.
End Release.
Print Assumptions complete.
Print Assumptions positive.
Print Assumptions catalog.
