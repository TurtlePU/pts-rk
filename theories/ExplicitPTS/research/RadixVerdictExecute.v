From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixVerdictRender RadixExecutePorts RadixVerdictWire RadixChoicePorts RadixRAMTrie RadixPoolSerial RadixMasterPorts RadixMasterFeed RadixPositionPorts RadixSerialCatalogPorts RadixLevelHost RadixLoadRules RadixScatterNext RadixReplyPorts RadixReplyValues RadixPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition native_data:=RadixVerdictRender.native_data.
Definition side q:=RadixSerialCatalogPorts.Front(RadixSerialCatalogPorts.fin(RadixPositionPorts.Mem q)).
Section Host.
Variable b:nat.
Inductive label:Set:=Base(e:RadixExecutePorts.label b)|Private(d:RadixVerdictWire.dat)|Reply(r:RadixVerdictWire.reply)|Cmd(c:RadixVerdictWire.phase).
Definition source s:=Base(@RadixExecutePorts.source b s).
Definition master s:=Base(@RadixExecutePorts.master b s).
Definition native s:=Base(@RadixExecutePorts.native b s).
Definition memory s:=source(@RadixMasterFeed.Front b(side s)).
Definition gauge b0:=source(@RadixMasterFeed.Front b(RadixExecutePorts.gauge b0)).
Definition wire s:=match s with RadixVerdictWire.C c=>Cmd c|RadixVerdictWire.R r=>Reply r|RadixVerdictWire.D d=>match native_data d with Some k=>native k|None=>match d with
 |RadixVerdictWire.RawEnd=>memory(RadixRAMTrie.hd NetWords.E)|RadixVerdictWire.RawBit z=>memory(RadixRAMTrie.hd(NetWords.Digit z))|RadixVerdictWire.GaugeEnd=>gauge false|RadixVerdictWire.GaugeBit=>gauge true|_=>Private d end end end.
Definition pos k:=match k with Base a=>RadixExecutePorts.pos a|Private d=>RadixVerdictWire.pos(RadixVerdictWire.D d)|Reply _=>true|Cmd _=>false end.
Definition aux k:=match k with Base a=>RadixExecutePorts.aux a|Private d=>RadixVerdictWire.aux(RadixVerdictWire.D d)|Reply r=>RadixVerdictWire.aux(RadixVerdictWire.R r)|Cmd c=>RadixVerdictWire.aux(RadixVerdictWire.C c)end.
Lemma wire_pol s:pos(wire s)=RadixVerdictWire.pos s. Proof. destruct s;try destruct d;reflexivity. Qed.
Lemma wire_aux s:aux(wire s)=RadixVerdictWire.aux s. Proof. destruct s;try destruct d;reflexivity. Qed.
Definition mem_view q:=match RadixChoicePorts.mem_head q with Some NetWords.E=>Some(RadixVerdictWire.D RadixVerdictWire.RawEnd)|Some(NetWords.Digit b)=>Some(RadixVerdictWire.D(RadixVerdictWire.RawBit b))|_=>None end.
Definition front_view s:=match s with RadixSerialCatalogPorts.Front x=>match RadixSerialCatalogPorts.fout x with Some(RadixPositionPorts.Mem q)=>mem_view q|_=>None end
 |RadixSerialCatalogPorts.Back s=>match RadixMasterFeed.sort_view(RadixSerialCatalogPorts.Back s)with Some RadixPorts.EndKey=>Some(RadixVerdictWire.D RadixVerdictWire.GaugeEnd)|Some(RadixPorts.Digit false)=>Some(RadixVerdictWire.D RadixVerdictWire.GaugeBit)|_=>None end end.
Definition see x:=match x with
 |Base(@RadixExecutePorts.Old _ (@RadixMasterPorts.Source _ (@RadixMasterFeed.Front _ f)))=>front_view f
 |Base(@RadixExecutePorts.Old _ (@RadixMasterPorts.Native _ n))=>match RadixExecutePorts.is_pack n with Some(RadixSeedFeed.P.Sort RadixPorts.EndKey)=>Some(RadixVerdictWire.D RadixVerdictWire.End)
 |Some(RadixSeedFeed.P.Sort(RadixPorts.Digit z))=>Some(RadixVerdictWire.D(RadixVerdictWire.Bit z))|Some(RadixSeedFeed.P.Sort RadixPorts.Branch)=>Some(RadixVerdictWire.D RadixVerdictWire.Branch)|_=>None end
 |Private RadixVerdictWire.Nil=>Some(RadixVerdictWire.D RadixVerdictWire.Nil)|Private RadixVerdictWire.Cell=>Some(RadixVerdictWire.D RadixVerdictWire.Cell)|Private RadixVerdictWire.Guard=>Some(RadixVerdictWire.D RadixVerdictWire.Guard)|Private RadixVerdictWire.Window=>Some(RadixVerdictWire.D RadixVerdictWire.Window)|Reply r=>Some(RadixVerdictWire.R r)|_=>None end.
Definition back_sort s:=match s with RadixPorts.EndKey=>Some(RadixVerdictWire.D RadixVerdictWire.End)|RadixPorts.Digit z=>Some(RadixVerdictWire.D(RadixVerdictWire.Bit z))|RadixPorts.Branch=>Some(RadixVerdictWire.D RadixVerdictWire.Branch)|_=>None end.
Lemma native_sort s:native(RadixLevelHost.sort s)=Base(@RadixExecutePorts.master b(RadixExecutePorts.in_pack(RadixSeedFeed.P.Sort s))). Proof. destruct s;reflexivity. Qed.
Lemma sort_seen s:see(native(RadixLevelHost.sort s))=back_sort s.
Proof. rewrite native_sort;lazymatch goal with |- _ = ?rhs=>change(match RadixExecutePorts.is_pack(RadixExecutePorts.in_pack(RadixSeedFeed.P.Sort s))with Some(RadixSeedFeed.P.Sort RadixPorts.EndKey)=>Some(RadixVerdictWire.D RadixVerdictWire.End)|Some(RadixSeedFeed.P.Sort(RadixPorts.Digit z))=>Some(RadixVerdictWire.D(RadixVerdictWire.Bit z))|Some(RadixSeedFeed.P.Sort RadixPorts.Branch)=>Some(RadixVerdictWire.D RadixVerdictWire.Branch)|_=>None end=rhs)end;rewrite RadixExecutePorts.pack_refl;destruct s;reflexivity. Qed.
Lemma decode_old s x:front_view s=Some x->wire x=source(@RadixMasterFeed.Front b s).
Proof. destruct s as[t|t];cbn [front_view].
 - destruct(RadixSerialCatalogPorts.fout t)as[[h|q|c]|]eqn:F;try discriminate;unfold mem_view;destruct(RadixChoicePorts.mem_head q)as[h|]eqn:R;try discriminate;destruct h;try discriminate;intro V;inversion V;subst;
   rewrite <-(RadixSerialCatalogPorts.fin_exact _ F),(RadixChoicePorts.mem_exact _ R);reflexivity.
 - destruct(RadixMasterFeed.sort_view(RadixSerialCatalogPorts.Back t))as[k|]eqn:F;try discriminate;destruct k;try destruct b0;try discriminate;intro V;inversion V;subst;rewrite <-(RadixMasterFeed.sort_exact _ F);reflexivity. Qed.
Lemma see_exact y x:see y=Some x->wire x=y.
Proof. destruct y as[[[a|m]| | | | ]|d|r|c];try discriminate.
 - destruct a as[s| | | | ];try discriminate;apply decode_old.
 - cbn [see];destruct(RadixExecutePorts.is_pack m)as[[s|c]|]eqn:F;try discriminate;destruct s;try discriminate;apply RadixExecutePorts.pack_exact in F;intros V;inversion V;subst;reflexivity.
 - destruct d;try discriminate;intros V;inversion V;reflexivity.
 - intros V;inversion V;reflexivity. Qed.
Definition table x y:option(graph label nat):= match y with Base b0=>match x with Base a=>option_map(place Base)(RadixExecutePorts.table a b0)|_=>None end
 |Cmd c=>match see x with Some s=>option_map(place wire)(RadixVerdictWire.table s(RadixVerdictWire.C c))|None=>None end|_=>None end.
Lemma active x c g:RadixVerdictWire.table x(RadixVerdictWire.C c)=Some g->see(wire x)=Some x.
Proof. destruct x as[d|r|p];[destruct d;try reflexivity;try solve[apply sort_seen];destruct c;try discriminate;reflexivity|reflexivity|destruct c;discriminate]. Qed.
Lemma wire_hit p n g:RadixVerdictWire.table p n=Some g->table(wire p)(wire n)=Some(place wire g).
Proof. destruct n as[d|r|c];try discriminate;intro Src;change(match see(wire p)with Some s=>option_map(place wire)(RadixVerdictWire.table s(RadixVerdictWire.C c))|None=>None end=Some(place wire g));now rewrite(active _ _ Src),Src. Qed.
Lemma base_table p n:table(Base p)(Base n)=option_map(place Base)(RadixExecutePorts.table p n). Proof. reflexivity. Qed.
Lemma source_hit p n g:RadixMasterFeed.table p n=Some g->table(source p)(source n)=Some(place source g).
Proof. intros Src;unfold source;rewrite base_table,(RadixExecutePorts.source_hit _ _ Src);cbn[option_map];rewrite place_twice;reflexivity. Qed.
Lemma master_table p n:table(master p)(master n)=option_map(place master)(RadixScatterNextMaster.table p n).
Proof. unfold master;rewrite base_table,RadixExecutePorts.master_table;destruct(RadixScatterNextMaster.table p n);cbn [option_map];[rewrite place_twice|];reflexivity. Qed.
Lemma native_table p n:table(native p)(native n)=option_map(place native)(RadixLevelHost.table p n).
Proof. unfold native;rewrite base_table,RadixExecutePorts.native_table;destruct(RadixLevelHost.table p n);cbn [option_map];[rewrite place_twice|];reflexivity. Qed.
Lemma memory_hit p n g:RadixRAMTrie.table p n=Some g->table(memory p)(memory n)=Some(place memory g).
Proof. intro Src;assert(Step:RadixPoolSerial.rules(S b)(RadixSerialCatalogPorts.fin(RadixPositionPorts.Mem p))(RadixSerialCatalogPorts.fin(RadixPositionPorts.Mem n))=
 Some(place(fun s=>RadixSerialCatalogPorts.fin(RadixPositionPorts.Mem s))g)).
 { change(option_map(place RadixPoolSerial.Core)(option_map(place RadixPoolWidth.Old)(option_map(place RadixPoolHost.K)(option_map(place RadixPositionPorts.Mem)(RadixRAMTrie.table p n))))=Some(place(fun s=>RadixSerialCatalogPorts.fin(RadixPositionPorts.Mem s))g));rewrite Src;cbn [option_map];rewrite !place_twice;reflexivity. }
 pose proof(RadixSerialCatalogPorts.fronthit _ _ _ Step)as SC;pose proof(@RadixMasterFeed.fhit b _ _ _ SC)as MF;pose proof(source_hit _ _ MF)as X;rewrite !place_twice in X;exact X. Qed.
Theorem signature:rules_well_formed pos aux table(24+S b).
Proof. intros x [z|d|r|c] g E0;try discriminate.
 - destruct x as[y| | | ];try discriminate;cbn [table]in E0;destruct(RadixExecutePorts.table y z)as[h|]eqn:R;try discriminate;injection E0 as <-;
   exact(@embedded _ _ Base (@RadixExecutePorts.pos b) pos (@RadixExecutePorts.aux b) aux (@RadixExecutePorts.table b)(24+S b)y z h(fun _=>eq_refl)(fun _=>eq_refl)(@RadixExecutePorts.signature b)R).
 - cbn [table]in E0;destruct(see x)as[s|]eqn:S0;try discriminate;destruct(RadixVerdictWire.table s(RadixVerdictWire.C c))as[h|]eqn:R;try discriminate;injection E0 as <-;rewrite <-(see_exact _ S0).
   destruct(@embedded _ _ wire RadixVerdictWire.pos pos RadixVerdictWire.aux aux RadixVerdictWire.table 12 s(RadixVerdictWire.C c)h wire_pol wire_aux RadixVerdictWire.signature R)as[L[N[K1[K2[K3 Z]]]]];repeat split;try assumption;lia. Qed.
End Host.
Print Assumptions signature.
Print Assumptions memory_hit.
