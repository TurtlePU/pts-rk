From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RecordCodec PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixParkHost RadixParkOpen RadixBankRestart RadixPoolRaw.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Start.
Variable b:nat.
Local Abbreviation T:=(RadixParkHost.label b).
Local Abbreviation q:=(@RadixParkHost.park b).
Local Abbreviation old:=(@RadixParkHost.old b).
Local Abbreviation pos:=(@RadixParkHost.pos b).
Local Abbreviation aux:=(@RadixParkHost.aux b).
Local Abbreviation base:=(@RadixParkHost.table b).
Definition backend x:=old(@RadixFinalPorts.source b(@RadixMasterFeed.Front b(RadixSerialCatalogBank.pool(RadixPoolRaw.pooldata x)))).
Definition c {A:Set} k(ts:list(term T A)):=node(q(RadixParkPorts.C k))ts.
Definition v:=@var T nat.
Definition restart:=RadixBankRestart.load backend false(v 0)(c RadixParkPorts.Continue[v 1;v 2;v 3;v 4;v 5;v 6;v 7]).
Definition start(p n:T):=match p,n with RadixPortUnion.Right(RadixParkPorts.C RadixParkPorts.Primed),RadixPortUnion.Right(RadixParkPorts.C RadixParkPorts.Begin)=>true|_,_=>false end.
Definition table p n:=if start p n then Some restart else base p n.
Lemma edge p n:start p n=true->p=q(RadixParkPorts.C RadixParkPorts.Primed) /\n=q(RadixParkPorts.C RadixParkPorts.Begin).
Proof. destruct p as[x|[s|c0]],n as[y|[t|d]];try discriminate;try destruct c0;try destruct d;try discriminate;auto. Qed.
Lemma active p n h:base p n=Some h->table p n=Some h.
Proof. unfold table;destruct(start p n)eqn:E;[destruct(@edge p n E)as[-> ->];discriminate|auto]. Qed.
Lemma checked:conserved(free_names restart)(seq 0 8)&&bound_ok restart&&graph_arity aux restart&&(size restart<=?24)=true.
Proof. reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table(24+S b).
Proof. intros p n h E;unfold table in E;destruct(start p n)eqn:A;[destruct(@edge p n A)as[-> ->];injection E as <-|eapply RadixParkHost.signature;eassumption].
 pose proof checked as H;rewrite !andb_true_iff,Nat.leb_le in H;destruct H as[[[F D] Ar] Size];repeat split;try reflexivity;auto using conservation,internal_ok;lia. Qed.
Lemma back_hit p n g:RadixBackendRelocate.table p n=Some g->table(backend p)(backend n)=Some(place backend g).
Proof. intro H;pose proof(@RadixPoolRaw.relocated p n g H)as P.
 pose proof(@RadixSerialCatalogBank.rawhit(S b)_ _ _ P)as B.
 assert(F:RadixMasterFeed.table(@RadixMasterFeed.Front b(RadixSerialCatalogBank.raw(RadixPoolWidth.data p)))(@RadixMasterFeed.Front b(RadixSerialCatalogBank.raw(RadixPoolWidth.data n)))=Some(place(@RadixMasterFeed.Front b)(place RadixSerialCatalogBank.raw(place RadixPoolWidth.data g))))by(cbn[RadixMasterFeed.table];now rewrite B).
 pose proof(@RadixFinalPorts.source_hit b _ _ _ F)as S0;pose proof(@RadixParkHost.keeps b _ _ _ S0)as K;apply active;rewrite !place_twice in K;exact K. Qed.
Lemma back_pol x:pos(backend x)=RadixBackendRelocate.pos x. Proof. reflexivity. Qed.
Lemma launched {A:Set}(bank marks origin positions pool past front saved:term T A):RadixBackendWire.path pos table
 (equation(c RadixParkPorts.Primed[bank;marks;origin;positions;pool;past;front;saved])(c RadixParkPorts.Begin[]))1 1
 (RadixBankRestart.load backend false bank(c RadixParkPorts.Continue[marks;origin;positions;pool;past;front;saved])).
Proof. apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
Theorem parsed w ws lib bank marks origin positions pool past front saved:length ws<2^w->Forall(fun x:list bool=>length x=w)ws->NetWords.regular(Nat.log2_up(length ws))bank->
 NetWords.words bank=map NetBits.stream ws++repeat NetWords.Blank(2^Nat.log2_up(length ws)-length ws)->RadixBackendScope.accepted false ws=true->CompactRecords.parse(records(map number ws))=Some lib->
 let k:=c RadixParkPorts.Continue[marks;origin;positions;pool;past;front;saved]in exists pt d,RadixBackendSyntax.represents pt(CompactRecords.library_node lib) /\RadixBackendSyntax.width_ok w pt /\RadixBackendWire.path pos table
 (equation(c RadixParkPorts.Primed[rename backend(RadixBackendRelocate.source bank);marks;origin;positions;pool;past;front;saved])(c RadixParkPorts.Begin[]))d d(RadixBankRestart.output backend pt bank k) /\d<=1+667*(length ws+1)*(w+1).
Proof. intros Q W R B OK Parse k;destruct(@RadixBankRestart.compact T backend pos table back_pol back_hit w ws lib bank k Q W R B OK Parse)as[pt[d[Rep[Fit[P D]]]]];exists pt,(1+d);repeat first[assumption|split];[eapply RadixBackendWire.link;[apply launched|exact P]|lia]. Qed.
Lemma native p n:table(old(@RadixFinalPorts.native b p))(old(@RadixFinalPorts.native b n))=option_map(place(fun x=>old(@RadixFinalPorts.native b x)))(RadixLevelHost.table p n).
Proof. apply RadixParkHost.native_table. Qed.
End Start.
Print Assumptions parsed.
