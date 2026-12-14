From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixFinalPorts RadixIndexHost RadixSerialCatalogBank RadixParkPorts RadixPortFallback.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition tags:=[RadixParkPorts.Indexed;RadixParkPorts.Next;RadixParkPorts.Shelf;RadixParkPorts.Row;RadixParkPorts.Stored;RadixParkPorts.Park;RadixParkPorts.Saved;
 RadixParkPorts.KeyEnd;RadixParkPorts.KeyBit false;RadixParkPorts.KeyBit true;RadixParkPorts.MemEnd;RadixParkPorts.MemBit false;RadixParkPorts.MemBit true;RadixParkPorts.GarbagePair].
Lemma full t:In t tags. Proof. destruct t;try destruct b;cbn;tauto. Qed.
Section Host.
Variable b:nat.
Local Abbreviation T:=(RadixFinalPorts.label b).
Definition f x:=@RadixIndexHost.source b(@RadixMasterFeed.Front b x).
Definition slice x:=f(RadixSerialCatalogPorts.inst(RadixAtlasPorts.Old x)).
Definition pool x:=f(RadixSerialCatalogBank.pool x).
Definition key x:=f(RadixResolveHost.from_raw x).
Definition mem x:=f(RadixVerdictExecute.side(RadixRAMTrie.hd x)).
Definition loc t:T:=@RadixFinalPorts.Old b(match t with
 |RadixParkPorts.Indexed=>RadixIndexHost.socket b(RadixIndexSocket.C RadixIndexSocket.Indexed)
 |RadixParkPorts.Next=>RadixIndexHost.socket b(RadixIndexSocket.C RadixIndexSocket.Next)
 |RadixParkPorts.Shelf=>RadixIndexHost.socket b(RadixIndexSocket.C RadixIndexSocket.Shelf)
 |RadixParkPorts.Row=>slice(RadixSliceHost.inst(RadixSliceRows.C RadixSliceRows.Row))|RadixParkPorts.Stored=>slice(RadixSliceHost.C RadixSliceHost.Stored)
 |RadixParkPorts.Park=>pool(RadixPoolHost.fromA(RadixArgumentHost.New(RadixArgumentHost.Park false)))
 |RadixParkPorts.Saved=>pool(RadixPoolHost.C RadixPoolHost.Saved)
 |RadixParkPorts.KeyEnd=>key(RadixChoicePorts.End RadixChoicePorts.KeyWord)|RadixParkPorts.KeyBit k=>key(RadixChoicePorts.Bit RadixChoicePorts.KeyWord k)
 |RadixParkPorts.GarbagePair=>f(RadixVerdictExecute.side(RadixRAMTrie.New RadixRAMTrie.Pair))
 |RadixParkPorts.MemEnd=>mem NetWords.E|RadixParkPorts.MemBit k=>mem(NetWords.Digit k) end).
Lemma inj p n:loc p=loc n->p=n.
Proof. destruct p,n;try discriminate;try reflexivity;intros E;now injection E as <-. Qed.
Definition eq_at (x:T)t:{x=loc t}+{x<>loc t}.
Proof. destruct t;try match goal with k:bool |- _=>destruct k end;RadixPortFallback.decide_tag. Defined.
Definition provide k:=match k with RadixParkPorts.S s=>Some(loc s)|_=>None end.
Definition identify (x:T):=option_map RadixParkPorts.S(RadixPortFallback.find_tag tags loc eq_at x).
Lemma reflects p x:provide p=Some x->identify x=Some p.
Proof. destruct p;try discriminate;intros E;injection E as <-;unfold identify;rewrite (@RadixPortFallback.reflect_tag _ _ tags loc eq_at s full inj);reflexivity. Qed.
Lemma actual x p:identify x=Some p->provide p=Some x.
Proof. unfold identify;destruct(RadixPortFallback.find_tag tags loc eq_at x)as[s|]eqn:T0;try discriminate;intros E;injection E as <-;cbn[provide];f_equal;eapply RadixPortFallback.exact_tag;eassumption. Qed.
Definition label:=@RadixPortUnion.label T RadixParkPorts.label.
Definition old:=@RadixPortUnion.Left T RadixParkPorts.label.
Definition park:=RadixPortUnion.install provide.
Definition pos:=RadixPortUnion.pos(@RadixFinalPorts.pos b)RadixParkPorts.pos.
Definition aux:=RadixPortUnion.aux(@RadixFinalPorts.aux b)RadixParkPorts.aux.
Definition table:=RadixPortFallback.table provide identify(@RadixFinalPorts.table b)RadixParkPorts.table.
Lemma pol p x:provide p=Some x->RadixFinalPorts.pos x=RadixParkPorts.pos p.
Proof. destruct p as[s|c];try discriminate;intros E;injection E as <-;destruct s;reflexivity. Qed.
Lemma ar p x:provide p=Some x->RadixFinalPorts.aux x=RadixParkPorts.aux p.
Proof. destruct p as[s|c];try discriminate;intros E;injection E as <-;destruct s;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table(24+S b).
Proof. apply(@RadixPortFallback.signature _ _ provide identify actual _ _ _ _ _ _ pol ar 20 (24+S b));[apply RadixFinalPorts.signature|apply RadixParkPorts.signature|lia]. Qed.
Lemma bridge p n g:RadixParkPorts.table p n=Some g->table(park p)(park n)=Some(place park g).
Proof. apply(@RadixPortFallback.hit _ _ provide identify reflects _ _);intros p0 n0 x y z h P N R H;
 destruct p0 as[a|c],n0 as[d|e];try discriminate;injection P as <-;injection N as <-;destruct a,d;discriminate. Qed.
Lemma keeps p n g:RadixFinalPorts.table p n=Some g->table(old p)(old n)=Some(place old g).
Proof. apply RadixPortFallback.base_hit. Qed.
Lemma polarity p:pos(park p)=RadixParkPorts.pos p.
Proof. apply(@RadixPortUnion.installed_pol _ _ provide _ _ pol). Qed.
Lemma outside x:(forall s,loc s<>x)->identify x=None.
Proof. intro H;unfold identify;destruct(RadixPortFallback.find_tag tags loc eq_at x)as[s|]eqn:E;[exfalso;apply(H s);eapply RadixPortFallback.exact_tag;eassumption|reflexivity]. Qed.
Lemma master_table p n:table(old(@RadixFinalPorts.master b p))(old(@RadixFinalPorts.master b n))=option_map(place(fun x=>old(@RadixFinalPorts.master b x)))(RadixScatterNextMaster.table p n).
Proof. assert(N:identify(@RadixFinalPorts.master b p)=None)by(apply outside;intros s;destruct s;discriminate).
 unfold table,old;rewrite RadixPortFallback.exact;[rewrite RadixFinalPorts.master_table;destruct(RadixScatterNextMaster.table p n);[cbn;rewrite place_twice|];reflexivity|unfold RadixPortUnion.more;cbn[RadixPortUnion.read];now rewrite N]. Qed.
Lemma native_table p n:table(old(@RadixFinalPorts.native b p))(old(@RadixFinalPorts.native b n))=option_map(place(fun x=>old(@RadixFinalPorts.native b x)))(RadixLevelHost.table p n).
Proof. assert(N:identify(@RadixFinalPorts.native b p)=None)by(apply outside;intros s;destruct s;discriminate).
 unfold table,old;rewrite RadixPortFallback.exact;[rewrite RadixFinalPorts.native_table;destruct(RadixLevelHost.table p n);[cbn;rewrite place_twice|];reflexivity|unfold RadixPortUnion.more;cbn[RadixPortUnion.read];now rewrite N]. Qed.
End Host.
Print Assumptions signature.
