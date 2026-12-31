From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixParkSource RadixParkGarbage.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition slot {T:Set} (xs:list(term T unit))n:=nth n xs(var tt).
Definition child {T:Set} n (x:term T unit):=match x with node _ xs=>slot xs n|var _=>var tt end.
Lemma mapped_slot {S T:Set}(i:S->T)xs n:slot(map(rename i)xs)n=rename i(slot xs n).
Proof. unfold slot;change(nth n(map(rename i)xs)(rename i(var tt))=rename i(nth n xs(var tt)));apply map_nth. Qed.
Lemma mapped_child {S T:Set}(i:S->T)n t:child n(rename i t)=rename i(child n t).
Proof. destruct t;[reflexivity|apply mapped_slot]. Qed.
Definition scraps {T:Set}(xs:list(term T unit)):=let get:=slot xs in let st:=get 11 in let mark:=get 8 in
 [child 1 st;child 3 st;child 4 st;child 5 st;child 6 st;child 7 st;child 8 st;child 1 mark;child 2 mark;
 get 1;get 4;get 5;get 6;get 9;get 10].
Lemma scraps_map {S T:Set}(i:S->T)xs:scraps(map(rename i)xs)=map(rename i)(scraps xs).
Proof. unfold scraps;now rewrite !mapped_slot,!mapped_child. Qed.
Section Archive.
Variable b:nat.
Local Abbreviation T:=(RadixFinalPorts.label b).
Local Abbreviation old:=(@RadixParkHost.old b).
Local Abbreviation prev:=(@RadixFinalPorts.Old b).
Local Abbreviation j:=(@RadixFinalPorts.source b).
Local Abbreviation k:=(@RadixFinalPorts.master b).
Local Abbreviation z:=(fun x=>prev(@RadixIndexHost.socket b x)).
Local Abbreviation target:=(term T unit).
Local Abbreviation own:=(RadixPositiveErase.owned (@RadixFinalPorts.pos b)(@RadixFinalPorts.aux b)4).
Definition pack (x y:target):=node(RadixParkHost.loc b RadixParkPorts.GarbagePair)[x;y].
Definition data q lib m rs rr bank:=map(rename prev)(RadixIndexSerial.retained b q lib m rs rr bank).
Definition field f x:=RadixIndexWiring.field z f x.
Definition rawarchive xs(owner total:target):=fold_right pack(pack owner total)(scraps xs).
Definition archive q lib m rs rr bank:=let f:=5+NetBits.width(S b)q in let ds:=RadixParkSource.viewdb b q lib rs in
 rawarchive(data q lib m rs rr bank)(field f(length ds))(field f(RadixChoiceBuild.mass ds)).
Lemma placed_data q lib m rs rr bank:RadixParkSource.data b q lib m rs rr bank=map(rename old)(data q lib m rs rr bank).
Proof. unfold RadixParkSource.data,data;rewrite map_map;apply map_ext;intro x;now rewrite rename_twice. Qed.
Lemma bridge xs owner total:rename old(rawarchive xs owner total)=
 RadixParkOpen.archive(@RadixParkHost.park b)(@RadixParkSource.source b(map(rename old)xs))(rename old owner)(rename old total).
Proof. unfold RadixParkOpen.archive,RadixParkOpen.first,RadixParkSource.source,rawarchive,scraps;cbn [RadixParkOpen.origin_rows RadixParkOpen.flags RadixParkOpen.interner RadixParkOpen.roots RadixParkOpen.zero RadixParkOpen.bounds RadixParkOpen.count RadixParkOpen.marker_bounds RadixParkOpen.row_end RadixParkOpen.package RadixParkOpen.original RadixParkOpen.extent RadixParkOpen.capacity RadixParkOpen.low RadixParkOpen.high fold_right].
 change(@RadixParkSource.child b)with(@child (RadixParkHost.label b)).
 assert(N:forall n,nth n(map(rename old)xs)(var tt)=rename old(slot xs n))by(intro;apply mapped_slot).
 rewrite !N,!mapped_child;reflexivity. Qed.
Lemma placed_field f n:rename old(field f n)=RadixIndexWiring.field (fun x=>old(z x)) f n.
Proof. unfold field,RadixIndexWiring.field;now rewrite !rename_twice. Qed.
Theorem actual q lib m rs rr bank:let f:=5+NetBits.width(S b)q in let ds:=RadixParkSource.viewdb b q lib rs in
 rename old(archive q lib m rs rr bank)=
 RadixParkOpen.archive(@RadixParkHost.park b)(@RadixParkSource.source b(RadixParkSource.data b q lib m rs rr bank))
 (RadixIndexWiring.field (fun x=>old(z x)) f (length ds))(RadixIndexWiring.field (fun x=>old(z x)) f (RadixChoiceBuild.mass ds)).
Proof. intros;unfold archive;rewrite bridge,placed_data,!placed_field;reflexivity. Qed.
Lemma pair_clean x y:own x=true->own y=true->own(pack x y)=true.
Proof. intros X Y;apply RadixStoreErase.two;[reflexivity|reflexivity|exact X|exact Y]. Qed.
Lemma source_clean(t:term(RadixMasterFeed.label b)unit):RadixPositiveErase.owned(@RadixMasterFeed.pos b)(@RadixMasterFeed.aux b)4 t=true->own(rename j t)=true.
Proof. apply(@RadixStoreErase.lift _ _ _ j (@RadixMasterFeed.pos b) _ (@RadixMasterFeed.aux b));[apply RadixMasterPorts.pol|apply RadixMasterPorts.ar]. Qed.
Lemma field_clean f n:own(field f n)=true.
Proof. unfold field,RadixIndexWiring.field,RadixChoiceWords.field;induction(digits f n);[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|assumption]]. Qed.
Lemma package_clean q lib m rs rr bank:own(slot(data q lib m rs rr bank)1)=true.
Proof. unfold data;rewrite mapped_slot;unfold RadixIndexSerial.retained,slot;cbn zeta;cbn [nth app];rewrite rename_twice;
 eapply(@RadixStoreErase.lift _ _ _ _ RadixScatterNextMaster.positive _ RadixScatterNextMaster.arity);[intros;reflexivity|intros;reflexivity|apply RadixMasterErase.package]. Qed.
Definition saved q lib m rs rr bank:=RadixMasterErase.retained b q lib m rs rr bank.
Definition st q lib m rs rr bank:=RadixMasterSocket.parked b(S(S(S(NetBits.width(S b)q))))lib m rs rr bank.
Lemma selected q lib m rs rr bank:let xs:=data q lib m rs rr bank in let ys:=saved q lib m rs rr bank in
 scraps xs=map(rename j)(map(fun n=>child n(st q lib m rs rr bank))[1;3;4;5;6;7;8])++
 map(rename j)(map(fun n=>child n(slot ys 8))[1;2])++[slot xs 1]++map(rename j)(map(slot ys)[2;4;6;9;10]).
Proof. intros xs ys;unfold scraps;cbv zeta;unfold xs,data;rewrite !mapped_slot,!mapped_child;
 unfold RadixIndexSerial.retained,slot;cbv zeta;unfold RadixMasterSocket.keep,RadixMasterHeader.kept,RadixMasterFeed.c;cbv zeta;cbn[nth app map];rewrite ?mapped_child, ?rename_twice;reflexivity. Qed.
Lemma stored q lib m rs rr bank:Forall(fun x=>own(rename j x)=true)(firstn 9(RadixParkGarbage.children(st q lib m rs rr bank))).
Proof. eapply Forall_impl;[|apply RadixParkGarbage.archived];intros x Good;apply source_clean,Good. Qed.
Lemma index_clean q lib m rs rr bank n:n<11->own(rename j(slot(saved q lib m rs rr bank)n))=true.
Proof. intro N;apply source_clean;apply (proj1(forallb_forall _ _)(RadixMasterErase.retained_owned b q lib m rs rr bank));apply nth_In;exact N. Qed.
Lemma chosen {S:Set} p a n (t:term S unit):RadixPositiveErase.owned p a 4 t=true->n<length(RadixParkGarbage.children t)->RadixPositiveErase.owned p a 4(child n t)=true.
Proof. destruct t as[u|c xs];[discriminate|cbn[child RadixParkGarbage.children];intros Safe N;exact(@RadixParkGarbage.child S unit p a 4 c xs _ Safe (nth_In xs(var tt)N))]. Qed.
Lemma clean_scraps q lib m rs rr bank:Forall(fun x=>own x=true)(scraps(data q lib m rs rr bank)).
Proof. rewrite selected,!Forall_app,!Forall_map;set(ys:=saved q lib m rs rr bank).
 pose proof(@stored q lib m rs rr bank)as S0.
 assert(Stored:forall n,n<9->own(rename j(child n(st q lib m rs rr bank)))=true).
 { intros n N;apply(proj1(Forall_forall _ _)S0);set(xs:=RadixParkGarbage.children(st q lib m rs rr bank));change(In(nth n xs(var tt))(firstn 9 xs)).
   assert(E:(n<?9)=true)by(now apply Nat.ltb_lt).
   pose proof(nth_firstn 9 xs n (var tt))as L;rewrite E in L;rewrite <-L;apply nth_In;exact N. }
 assert(Mark:forall n,n<3->own(rename j(child n(slot ys 8)))=true).
 { intros n N;rewrite <-mapped_child;apply chosen;[exact(@index_clean q lib m rs rr bank 8 ltac:(lia))|exact N]. }
 repeat first[split|constructor|apply Stored;lia|apply Mark;lia|apply index_clean;lia|apply package_clean]. Qed.
Theorem positive q lib m rs rr bank:own(archive q lib m rs rr bank)=true.
Proof. unfold archive,rawarchive;cbv zeta;pose proof(clean_scraps q lib m rs rr bank)as Good;induction Good;[apply pair_clean;apply field_clean|apply pair_clean;assumption]. Qed.
End Archive.
Print Assumptions actual.
Print Assumptions positive.
