From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixChoicePorts RadixChoiceWords.
From PTSrk.ExplicitPTS.research Require RadixBackendWire RadixRAMTrie.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition bounded f h t:=RadixRAMTrie.fits h t /\forall key,length key=h->RadixRAMTrie.entry_fee(RadixRAMTrie.read key t)<=2*f.
Lemma blank_db f h:bounded f h RadixRAMTrie.Empty.
Proof. split;[constructor|intros;rewrite RadixRAMTrie.empty_read;cbn;lia]. Qed.
Definition cell f index extent:RadixBackendIndexed.entry:=((tag,digits f index),digits f extent).
Lemma updated f h t key id n:bounded f h t->length key=h->bounded f h(RadixRAMTrie.write key(cell f id n)t).
Proof. intros[Well Bound]Sz;split;[rewrite <-Sz;apply RadixRAMTrie.update_shape;now rewrite Sz|].
 intros k K;rewrite (@RadixRAMTrie.read_write key(cell f id n)t ltac:(now rewrite Sz) k ltac:(lia));destruct(list_eq_dec Bool.bool_dec key k);[cbn[RadixRAMTrie.entry_fee cell];rewrite !digits_length;lia|now apply Bound]. Qed.
Definition basekey f i:=digits f i.
Definition groupkey f i(k:list bool):=k++digits f i.
Definition which f i k:=match k with None=>basekey f i|Some x=>groupkey f i x end.
Definition record:=(option(list bool)*nat)%type.
Definition width f(row:record):=match fst row with None=>True|Some bs=>length bs=f end.
Definition databases:=(RadixRAMTrie.trie*RadixRAMTrie.trie)%type.
Definition valid f(db:databases):=bounded f f(fst db) /\bounded f(2*f)(snd db).
Definition update f i j(db:databases)(row:record):databases:=
 let '(k,n):=row in let a:=cell f j n in match k with None=>(RadixRAMTrie.write(basekey f i)a(fst db),snd db)
 |Some x=>(fst db,RadixRAMTrie.write(groupkey f i x)a(snd db))end.
Lemma group_length f i k:length k=f->length(groupkey f i k)=2*f.
Proof. intro W;unfold groupkey;rewrite length_app,digits_length,W;lia. Qed.
Lemma update_ok f i j db row:valid f db->width f row->valid f(update f i j db row).
Proof. destruct db as[l r],row as[[k|]n];cbn[valid update width fst snd];intros[L R] W;split;try assumption;apply updated;auto using group_length,digits_length. Qed.
Definition key {A:Set} k:term label A:=match k with None=>r Default[]|Some bs=>r Key[rawword KeyWord bs]end.
Fixpoint rows {A:Set} f(xs:list record):term label A:=match xs with []=>r Stop[]|(k,n)::tl=>r Line[key k;field f n;rows f tl]end.
Definition pending {A:Set} f i j db xs os(o:term label A):=lines(rows f xs)(field f i)(field f j)(store(fst db))(store(snd db))os o.
Local Abbreviation run:=(RadixBackendWire.path pos table).
Lemma reclaimed {A:Set} old flag(tree other rest:term label A):exists d,run(equation(tr RadixRAMTrie.Reply[tree;val_ old])(c(Stored flag)[other;rest]))d d(resume flag tree other rest) /\
 d<=RadixRAMTrie.entry_fee old+6.
Proof. destruct old as[[[s a]v]|];[|exists(1+1);split;[step1;destruct flag;fire|cbn;lia]].
 set(finish:=c(Finish flag)[tree;other;rest]);set(k:=c Clean1[mw v;finish]);
 eexists;split;[step1;step1;eapply RadixBackendWire.link;[apply drop_mem|];step1;eapply RadixBackendWire.link;[apply drop_mem|destruct flag;fire]|cbn[RadixRAMTrie.entry_fee];lia]. Qed.
Definition carry {A:Set} f i j xs os(o:term label A):=c Rest[rows f xs;os;field f i;field f j;o].
Lemma save {A:Set} f i j db row xs os(o:term label A):valid f db->width f row->
 let '(k,n):=row in let a:=payload(digits f j)(digits f n)in let rest:=carry f i(S j)xs os o in
 exists d,run(equation(key k)(c Choose[mw(basekey f i);a;store(fst db);store(snd db);rest]))d d
 (pending f i(S j)(update f i j db row)xs os o) /\ d<=10*f+13.
Proof. destruct row as[[x|]n],db as[l r];cbn[width fst snd];intros[[L LB][R RB]] Fit;set(a:=payload(digits f j)(digits f n):term label A);set(rest:=carry f i(S j)xs os o).
 - set(k:=groupkey f i x);assert(K:length k=2*f)by(apply group_length,Fit);set(cont:=c(Stored true)[store l;rest]).
   pose proof(@move A KeyWord x (digits f i)(c AtKey[a;store r;cont]))as M;
   pose proof(@trie_put A k r(digits f j)(digits f n)cont ltac:(now rewrite K))as Put;
   destruct(@reclaimed A (RadixRAMTrie.read k r)true(store(RadixRAMTrie.write k(cell f j n)r))(store l)rest)as[d[C0 B]];
   eexists;split;[step1;eapply RadixBackendWire.link;[exact M|];step1;eapply RadixBackendWire.link;[exact Put|];eapply RadixBackendWire.link;[exact C0|fire]|specialize(RB k K);cbn[snd]in RB;lia].
 - set(k:=basekey f i);assert(K:length k=f)by apply digits_length;set(cont:=c(Stored false)[store r;rest]).
   pose proof(@trie_put A k l(digits f j)(digits f n)cont ltac:(now rewrite K))as Put;
   destruct(@reclaimed A (RadixRAMTrie.read k l)false(store(RadixRAMTrie.write k(cell f j n)l))(store r)rest)as[d[C0 B]];
   eexists;split;[step1;eapply RadixBackendWire.link;[exact Put|];eapply RadixBackendWire.link;[exact C0|fire]|specialize(LB k K);cbn[fst]in LB;lia]. Qed.
Theorem line {A:Set} f i j db row xs os(o:term label A):S i<2^f->S j<2^f->valid f db->width f row->
 exists d,run(pending f i j db(row::xs)os o)d d(pending f i(S j)(update f i j db row)xs os o) /\ d<=16*f+20.
Proof. destruct row as[k n];intros I J V W;
 set(owner_cont:=c ClonedOwner[key k;field f n;rows f xs;field f j;store(fst db);store(snd db);os;o]);
 set(view_cont:=c ClonedView[key k;field f n;rows f xs;field f i;mw(digits f i);store(fst db);store(snd db);os;o]);
 set(rest:=carry f i(S j)xs os o);set(len_cont:=c Length[key k;mw(digits f i);mw(digits f j);store(fst db);store(snd db);rest]);
 pose proof(@advance_at A f i false owner_cont I)as Ix;pose proof(@advance_at A f j true view_cont J)as Jx;
 pose proof(@move A Field(digits f n)[]len_cont)as Len;rewrite app_nil_r,digits_length in Len.
 destruct(@save A f i j db(k,n)xs os o V W)as[d[Run C0]].
 eexists;split;[step1;eapply RadixBackendWire.link;[exact Ix|];step1;eapply RadixBackendWire.link;[exact Jx|];step1;eapply RadixBackendWire.link;[exact Len|];step1;exact Run|lia]. Qed.
Print Assumptions line.
