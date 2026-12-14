From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMNames Intervals CompactScope CompactRecords RecordCodec RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixIndexSerial RadixParkHost RadixParkOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Physical.
Variable b:nat.
Local Abbreviation T:=(RadixParkHost.label b).
Local Abbreviation park:=(@RadixParkHost.park b).
Local Abbreviation i:=(fun x=>@RadixParkHost.old b(@RadixFinalPorts.Old b x)).
Local Abbreviation j:=(fun x=>i(@RadixIndexHost.source b x)).
Local Abbreviation socket:=(fun x=>i(@RadixIndexHost.socket b x)).
Local Abbreviation wire:=(term T unit).
Definition child n(t:wire):=match t with var _=>var tt|node _ xs=>nth n xs(var tt)end.
Definition source(data:list wire):@RadixParkOpen.source T unit:=let a:=fun n=>nth n data(var tt)in let mark:=a 8 in let st:=a 11 in let hold:=child 9 st in let pool:=child 2 hold in
 RadixParkOpen.Source(a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(a 6)(a 7)(child 1 mark)(child 2 mark)(a 9)(a 10)(child 0 st)(child 1 st)(child 2 st)(child 3 st)(child 4 st)(child 5 st)(child 6 st)(child 7 st)(child 8 st)(child 0 hold)(child 1 hold)(child 0 pool)(child 1 pool)(child 2 pool).
Lemma digits_key hold bs:rename j(RadixMasterSocket.draw b(RadixAtlasEncoding.draw hold(RadixSliceRun.relative bs)))=@RadixParkOpen.key T unit park bs.
Proof. induction bs;[reflexivity|].
 exact(f_equal(fun z=>RadixParkOpen.s park(RadixParkPorts.KeyBit a)[z])IHbs). Qed.
Lemma nested_key hold bs:rename i(rename (@RadixIndexHost.source b)(RadixMasterSocket.draw b(RadixAtlasEncoding.draw hold(RadixSliceRun.relative bs))))=RadixParkOpen.key park bs.
Proof. rewrite rename_twice;apply digits_key. Qed.
Definition data q lib m rs rr bank:=map(rename i)(RadixIndexSerial.retained b q lib m rs rr bank).
Definition viewdb q lib rs:=let f:=5+NetBits.width(S b)q in RadixChoicePresence.full f rs(RadixOperands.file_operands lib).
Definition exposed q lib m rs rr bank:=let f:=5+NetBits.width(S b)q in let ds:=viewdb q lib rs in let db:=RadixChoicePresence.db f ds in
 RadixParkOpen.opened park(source(data q lib m rs rr bank))(RadixClassGroups.name f rs AdaptiveMarker.marker)
 (RadixIndexWiring.field socket f(length ds))(RadixIndexWiring.field socket f(RadixChoiceBuild.mass ds))(RadixIndexWiring.store_ socket(fst db))(RadixIndexWiring.store_ socket(snd db))(RadixIndexWiring.word socket(digits f 0)).
Lemma placed_field f n:rename i(RadixIndexWiring.field(@RadixIndexHost.socket b)f n)=RadixIndexWiring.field socket f n.
Proof. unfold RadixIndexWiring.field;rewrite rename_twice;reflexivity. Qed.
Lemma placed_store t:rename i(RadixIndexWiring.store_(@RadixIndexHost.socket b)t)=RadixIndexWiring.store_ socket t.
Proof. unfold RadixIndexWiring.store_;rewrite rename_twice;reflexivity. Qed.
Lemma placed_word bs:rename i(RadixIndexWiring.word(@RadixIndexHost.socket b)bs)=RadixIndexWiring.word socket bs.
Proof. unfold RadixIndexWiring.word;rewrite rename_twice;reflexivity. Qed.
Lemma get data n:rename i(RadixIndexWiring.arg data n)=RadixIndexWiring.arg(map(rename i)data)n.
Proof. revert n;induction data;intros[|n];try reflexivity;apply IHdata. Qed.
Lemma rendered db0 f ds:place i(RadixIndexWiring.result(@RadixIndexHost.socket b)db0 f ds)=RadixIndexWiring.result socket(map(rename i)db0)f ds.
Proof. unfold RadixIndexWiring.result,RadixIndexWiring.shelf;cbn[place RadixIndexWiring.c rename map];now rewrite !placed_field,!placed_store,placed_word,!get. Qed.
Lemma marker_row q lib m rs rr bank:let f:=5+NetBits.width(S b)q in let st:=data q lib m rs rr bank in let d:=source st in
 RadixIndexWiring.arg st 8=RadixParkOpen.s park RadixParkPorts.Row[RadixParkOpen.key park(RadixClassGroups.name f rs AdaptiveMarker.marker);RadixParkOpen.marker_bounds d;RadixParkOpen.row_end d].
Proof. intros f st d;set(k:=3+NetBits.width(S b)q);set(hold:=RadixMasterSocket.holding k lib m rs rr bank);set(bs:=RadixClassGroups.name f rs AdaptiveMarker.marker).
 change(RadixParkOpen.s park RadixParkPorts.Row[rename i(rename (@RadixIndexHost.source b)(RadixMasterSocket.draw b(RadixAtlasEncoding.draw hold(RadixSliceRun.relative bs))));RadixParkOpen.marker_bounds d;RadixParkOpen.row_end d]=RadixParkOpen.s park RadixParkPorts.Row[RadixParkOpen.key park bs;RadixParkOpen.marker_bounds d;RadixParkOpen.row_end d]);now rewrite nested_key. Qed.
Lemma parked_source q lib m rs rr bank:let st:=data q lib m rs rr bank in RadixIndexWiring.arg st 11=RadixParkOpen.stored park(source st).
Proof. reflexivity. Qed.
Lemma socket_value q lib m rs rr bank:let f:=5+NetBits.width(S b)q in let ds:=viewdb q lib rs in let db:=RadixChoicePresence.db f ds in let st:=data q lib m rs rr bank in
 place i(RadixIndexSerial.indexed b q lib m rs rr bank)=RadixParkOpen.socket park(source st)(RadixClassGroups.name f rs AdaptiveMarker.marker)
 (RadixIndexWiring.field socket f(length ds))(RadixIndexWiring.field socket f(RadixChoiceBuild.mass ds))(RadixIndexWiring.store_ socket(fst db))(RadixIndexWiring.store_ socket(snd db))(RadixIndexWiring.word socket(digits f 0)).
Proof. intros f ds db st;unfold RadixIndexSerial.indexed;rewrite rendered;lazymatch goal with |- _ = ?rhs => change(RadixIndexWiring.result socket st f ds=rhs)end.
 assert(M:RadixIndexWiring.arg st 8=RadixParkOpen.s park RadixParkPorts.Row[RadixParkOpen.key park(RadixClassGroups.name f rs AdaptiveMarker.marker);RadixParkOpen.marker_bounds(source st);RadixParkOpen.row_end(source st)])by apply marker_row.
 assert(Park:RadixIndexWiring.arg st 11=RadixParkOpen.stored park(source st))by apply parked_source.
 unfold RadixIndexWiring.result,RadixIndexWiring.shelf;cbv zeta;rewrite M,Park;reflexivity. Qed.
Theorem unseal q lib m rs rr bank:let f:=5+NetBits.width(S b)q in let name:=RadixClassGroups.name f rs AdaptiveMarker.marker in
 RadixBackendWire.path(@RadixParkHost.pos b)(@RadixParkHost.table b)(place i(RadixIndexSerial.indexed b q lib m rs rr bank))(8+2*length name)(8+2*length name)(exposed q lib m rs rr bank).
Proof. intros f name;rewrite socket_value;apply(@RadixParkOpen.unseal T unit park (@RadixParkHost.pos b)(@RadixParkHost.table b)(@RadixParkHost.polarity b)(@RadixParkHost.bridge b)). Qed.
End Physical.
Print Assumptions unseal.
