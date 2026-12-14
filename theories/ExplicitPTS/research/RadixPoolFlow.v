From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft CompactRecords.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixPoolHost RadixPoolSteps.
From PTSrk.ExplicitPTS.research Require RadixPoolDirectory RadixPositionScan RadixArgumentFlow RadixJointInput.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition source_in {U:Set} w mode pt(marks bank o:term label U):=equation(orig(ready mode)[rename syntax pt;marks;bank])(c Launch[bytes(digits w 0);o]).
Definition previous {U:Set} w mode pt(marks bank o:term label U):=equation(orig(ready mode)[rename syntax pt;marks;bank])(orig start[orig cfg[bytes(digits w 0);o]]).
Definition saved {U:Set} w lib(o:term label U):=c Saved[mstore(RadixPoolDirectory.store_for w lib);amap w(RadixPoolDirectory.list_for lib);o].
Definition end_ {U:Set} w mode pt(marks bank o:term label U):=c(Ready mode)[rename syntax pt;bytes(digits w 0);marks;bank;o].
Definition state {U:Set} w i xs acc(o:term label U):=equation(slots w xs)(c Enumerate[bytes(digits w i);amap w acc;o]).
Definition map_start {U:Set} w ds(o:term label U):=equation(amap w ds)(zc RadixPositionPorts.MapDir[mstore(RadixRAMTrie.Empty);o]).
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma dir_bits {U:Set} bs:rename K(@RadixPositionScan.word U RadixPositionPorts.Dir bs)=bytes bs.
Proof. induction bs;[reflexivity|change(@node label U(fromO(O.Keep(O.P.Bit a)))[rename K(RadixPositionScan.word RadixPositionPorts.Dir bs)]=node(fromO(O.Keep(O.P.Bit a)))[bytes bs]);now rewrite IHbs]. Qed.
Lemma map_node {U:Set} w p q ds:@amap U w((p,q)::ds)=aa RadixPositionPorts.DirRow[bytes(digits w p);bytes(digits w q);amap w ds].
Proof. unfold amap;cbn [RadixPositionScan.directory rename map RadixPositionPorts.old];rewrite !dir_bits;reflexivity. Qed.
Lemma enumerate {U:Set} w xs:forall i acc(o:term label U),i+length xs<=2^w->exists d,W.path pos table(state w i xs acc o)d d
 (map_start w(rev(RadixPoolDirectory.assigned i xs)++acc)o) /\ d<=(2*w+3)*length xs+w+2.
Proof. induction xs as[|[b p]xs IH];intros i acc o Cap.
 - exists(1+S(length(digits w i)));split;[step1;apply clear|rewrite digits_length;cbn [length];lia].
 - destruct(IH(S i)((p,i)::acc)o ltac:(cbn[length]in Cap;lia))as[d[Next D0]].
   pose proof(@tick U w i true(c Seal[bytes(digits w p);slots w xs;amap w acc;o])ltac:(cbn[length]in Cap;lia))as Number;change(Nat.b2n true)with 1 in Number;rewrite (Nat.add_1_r i) in Number.
   cbn [RadixPoolDirectory.assigned rev];rewrite <-app_assoc;cbn [List.app];unfold state in Next at 1;rewrite map_node in Next.
   exists(1+((2*w+1)+(1+d)));split;[step1;eapply W.link;[exact Number|];step1;exact Next|cbn[length];nia]. Qed.
Lemma original_word {X Y:Set} k b(f:X->term label Y):sub_term f(rename K(@RadixPositionScan.word X k b))=rename K(RadixPositionScan.word k b).
Proof. induction b;[reflexivity|cbn [RadixPositionScan.word RadixPositionPorts.old rename sub_term map];now rewrite IHb]. Qed.
Lemma map_ground {X Y:Set} w ds(f:X->term label Y):sub_term f(rename K(@RadixPositionScan.directory X w ds))=amap w ds.
Proof. induction ds as[|[p q]ds IH];[reflexivity|unfold amap in *;cbn [RadixPositionScan.directory RadixPositionPorts.old rename sub_term map];rewrite !original_word,IH;reflexivity]. Qed.
Lemma memory {X Y:Set} b(f:X->term label Y):sub_term f(rename K(@RadixPositionScan.memword X b))=rename K(RadixPositionScan.memword b).
Proof. induction b;[reflexivity|change(node(K(RadixPositionPorts.Mem(RadixRAMTrie.hd(NetWords.Digit a))))[sub_term f(rename K(RadixPositionScan.memword b))]=node(K(RadixPositionPorts.Mem(RadixRAMTrie.hd(NetWords.Digit a))))[rename K(RadixPositionScan.memword b)]);now rewrite IHb]. Qed.
Lemma value_ground {X Y:Set} a(f:X->term label Y):sub_term f(rename K(@RadixPositionScan.val_ X a))=rename K(RadixPositionScan.val_ a).
Proof. destruct a as[[[s k]e]|];[unfold RadixPositionScan.val_;cbn [RadixRAMTrie.value RadixRAMTrie.payload rename sub_term map];fold(@RadixPositionScan.memword X k)(@RadixPositionScan.memword X e);now rewrite !memory|reflexivity]. Qed.
Lemma store_ground {X Y:Set} t(f:X->term label Y):sub_term f(rename K(@RadixPositionScan.store X t))=mstore t.
Proof. induction t;[reflexivity|change(node(K(RadixPositionPorts.Mem(RadixRAMTrie.New RadixRAMTrie.Tip)))[sub_term f(rename K(RadixPositionScan.val_(Some v)))]=node(K(RadixPositionPorts.Mem(RadixRAMTrie.New RadixRAMTrie.Tip)))[rename K(RadixPositionScan.val_(Some v))]);now rewrite value_ground|
 change(node(K(RadixPositionPorts.Mem(RadixRAMTrie.New RadixRAMTrie.Pair)))[sub_term f(rename K(RadixPositionScan.store t1));sub_term f(rename K(RadixPositionScan.store t2))]=node(K(RadixPositionPorts.Mem(RadixRAMTrie.New RadixRAMTrie.Pair)))[mstore t1;mstore t2]);now rewrite IHt1,IHt2]. Qed.
Lemma directory {U:Set} w lib mode pt(h bank o:term label U):RadixArgumentLayout.lib_size lib<=2^w->
 exists d,W.path pos table(map_start w(RadixPoolDirectory.list_for lib)(end_ w mode pt h bank o))d d(previous w mode pt h bank(saved w lib o)) /\ d<=(9*w+14)*length(RadixPoolDirectory.list_for lib)+2.
Proof. intro Cap;destruct(@RadixPositionScan.source_directory unit w(RadixPoolDirectory.list_for lib)(@RadixPoolDirectory.numeric_keys lib w Cap)RadixRAMTrie.Empty(var tt)(RadixRAMTrie.empty w)(fun k _=>RadixRAMTrie.empty_read k))as[d[Build C0]];
 set(kont:=end_ w mode pt h bank o);pose proof(@W.transferred _ _ _ _ K(fun _:unit=>kont)RadixPositionPorts.pos pos RadixPositionPorts.table table(fun _=>eq_refl)front _ _ _ _ Build)as Run.
 change(W.path pos table(equation(sub_term(fun _:unit=>kont)(rename K(RadixPositionScan.directory w(RadixPoolDirectory.list_for lib))))(zc RadixPositionPorts.MapDir[mstore RadixRAMTrie.Empty;kont]))d d
 (equation(zc RadixPositionPorts.DirBuilt[sub_term(fun _:unit=>kont)(rename K(RadixPositionScan.store(RadixPoolDirectory.store_for w lib)));sub_term(fun _:unit=>kont)(rename K(RadixPositionScan.directory w(RadixPoolDirectory.list_for lib)))])kont))in Run;
 rewrite !map_ground,store_ground in Run;exists(d+1);split;[eapply W.link;[exact Run|fire]|lia]. Qed.
Theorem source {U:Set} w mode pt lib(h bank o:term label U):T.represents pt(CompactRecords.library_node lib)->RadixArgumentLayout.lib_size lib<=2^w->
 exists d,W.path pos table(source_in w mode pt h bank o)d d(previous w mode pt h bank(saved w lib o)) /\
 d<=3*agents pt+(14*w+26)*RadixArgumentLayout.lib_size lib+8*w+15.
Proof. intros Rep Cap;destruct(RadixOperandForest.complete Rep)as[x[-> Eq]];set(t:=@drawing U x);set(n:=RadixArgumentLayout.lib_size lib).
 assert(Size:O.Bounds.nodes x=n)by(unfold n,O.Bounds.nodes,RadixArgumentLayout.lib_size;now rewrite <-Eq).
 assert(Ct:length(RadixPoolSites.file_at lib 0)<=n)by(apply RadixPoolDirectory.count).
 set(Key:=end_ w mode t h bank o);set(xs:=RadixPoolSites.file_at lib 0);set(en:=c Enumerate[bytes(digits w 0);amap w [];Key]).
 destruct(@directory U w lib mode t h bank o Cap)as[dm[Map CM]].
 assert(Lm:length(RadixPoolDirectory.list_for lib)=length xs)by(unfold RadixPoolDirectory.list_for,xs;rewrite length_rev,RadixPoolDirectory.assigned_length;reflexivity).
 fold xs in Ct;fold n in Cap;destruct(@enumerate U w xs 0 [] Key ltac:(lia))as[de[Enum CE]];rewrite app_nil_r in Enum.
 destruct(@collect U w x lib en(eq_sym Eq))as[dc[Fetch CF]].
 set(z:=bytes(digits w 0):term label U);set(phase:=c(Start mode)[owned w 0 x;bytes(digits w n);source x;h;bank;o]);
 set(done_:=c(Tree mode)[z;source x;h;bank;o]);set(dup:=c(Numerals mode)[source x;source x;h;bank;o]).
 assert(Fit:0<2^w)by(assert(2^w<>0)by(apply Nat.pow_nonzero;lia);lia).
 pose proof(@number U w x done_ ltac:(lia))as Num;rewrite Size in Num.
 pose proof(@tick U w 0 false dup Fit)as Cp0;pose proof(@tick U w 0 false phase Fit)as Cp1.
 exists(1+(OldCopy.fee x+(1+((2*w+1)+(1+(O.fee w x+(1+((2*w+1)+(1+(S(length(digits w n))+(dc+(de+dm))))))))))));split.
 - step1;eapply W.link;[apply copy_tree|];step1;eapply W.link;[exact Cp0|];step1;eapply W.link;[exact Num|];step1;eapply W.link;[exact Cp1|];step1;
 eapply W.link;[apply clear|];eapply W.link;[exact Fetch|];eapply W.link;[exact Enum|exact Map].
 - pose proof(@OldCopy.budget U x);pose proof(@RadixOperandInstall.charged U x);pose proof(O.cost w x);
   unfold P.load in CF;rewrite Size in CF;rewrite digits_length;unfold t,n,xs in *;nia.
Qed.
Print Assumptions source.
