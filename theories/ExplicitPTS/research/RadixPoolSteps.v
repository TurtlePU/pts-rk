From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector NetALU RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft CompactRecords.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixPoolHost.
From PTSrk.ExplicitPTS.research Require RadixPoolSites RadixPoolDirectory RadixPositionScan.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Definition intoSh s:=fromA(RadixArgumentHost.Core(RadixArgumentHost.H.Core s)).
Definition syntax s:=intoSh(Sh.syntax s).
Definition source {U:Set} x:term label U:=rename syntax(drawing x).
Definition bytes {U:Set}(b:list bool):term label U:=rename fromO(O.bytes b).
Definition owned {U:Set} w i x:term label U:=rename fromO(O.owned w i x).
Fixpoint slots {U:Set} w (xs:list RadixPoolSites.site):term label U:=match xs with []=>pick P.Nil[]|(b,i)::tl=>pick(P.Slot b)[bytes(digits w i);slots w tl]end.
Definition amap {U:Set} w ds:term label U:=rename K(RadixPositionScan.directory w ds).
Definition mstore {U:Set} v:term label U:=rename K(RadixPositionScan.store v).
Lemma ahit p n g:RadixArgumentHost.table p n=Some g->table(fromA p)(fromA n)=Some(place fromA g).
Proof. intro E;pose proof(@RadixJointNameHost.input_hit _ _ _ E)as H1;pose proof(@RadixDepthHost.input_hit _ _ _ H1)as H2;pose proof(@RadixPositionPorts.front_hit _ _ _ H2)as H3;
 unfold fromA;rewrite front,H3;cbn [option_map];now rewrite !place_twice. Qed.
Lemma shit p n g:Sh.table p n=Some g->table(intoSh p)(intoSh n)=Some(place intoSh g).
Proof. intro E;pose proof(@ahit _ _ _ (@RadixArgumentHost.core_hit _ _ _ (@RadixArgumentHost.H.core_hit _ _ _ E)))as R0;
 now rewrite !place_twice in R0. Qed.
Lemma abytes {U:Set} bs:rename fromA(@RadixArgumentFlow.bytes U bs)=bytes bs.
Proof. unfold bytes;rewrite <-RadixArgumentFlow.obytes,rename_twice;reflexivity. Qed.
Lemma ground {U V0:Set} bs(f:U->term label V0):sub_term f(@bytes U bs)=bytes bs.
Proof. induction bs;[reflexivity|change(node(fromO(O.Keep(O.P.Bit a)))[sub_term f(bytes bs)]=node(fromO(O.Keep(O.P.Bit a)))[bytes bs]);now rewrite IHbs]. Qed.
Lemma copy_tree {U:Set} x(o:term label U):W.path pos table(equation(source x)(orig(clone OldCopy.Clone)[o]))(OldCopy.fee x)(OldCopy.fee x)
 (equation(orig(clone OldCopy.Pair)[source x;source x])o).
Proof. pose proof(@Sh.copy_path unit x(var tt))as E;pose proof(@transfer _ _ _ intoSh(fun _:unit=>o)Sh.pos Sh.table(fun _=>eq_refl)shit _ _ _ _ E)as Go;
 unfold graft in Go;cbn [place sub_graph rename sub_term map]in Go;rewrite !rename_twice,!Sh.ground in Go;exact Go. Qed.
Lemma oterm {U V0:Set}(f:U->term label V0)w i x:sub_term f(@owned U w i x)=owned w i x.
Proof. revert i;induction x;intro i;unfold owned in *;cbn[O.owned O.row O.ctl rename sub_term map];
 pose proof(@ground U V0)as Words;unfold bytes in Words;rewrite !Words,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Lemma number {U:Set} w x(o:term label U):O.Bounds.nodes x<=2^w->
 W.path pos table(equation(source x)(oz O.Assign[bytes(digits w 0);o]))(O.fee w x)(O.fee w x)
 (equation(oz O.Done[owned w 0 x;bytes(digits w(O.Bounds.nodes x))])o).
Proof. intro Fit;pose proof(@RadixArgumentFlow.numbered unit w x(var tt)Fit)as E;pose proof(@transfer _ _ _ fromA(fun _:unit=>o)RadixArgumentHost.pos RadixArgumentHost.table(fun _=>eq_refl)ahit _ _ _ _ E)as Go.
 change(W.path pos table(equation(sub_term(fun _:unit=>o)(rename fromA(rename RadixArgumentFlow.syntax(drawing x))))(oz O.Assign[sub_term(fun _:unit=>o)(rename fromA(RadixArgumentFlow.bytes(digits w 0)));o]))
 (O.fee w x)(O.fee w x)(equation(oz O.Done[sub_term(fun _:unit=>o)(rename fromA(RadixArgumentFlow.tree w 0 x));sub_term(fun _:unit=>o)(rename fromA(RadixArgumentFlow.bytes(digits w(O.Bounds.nodes x))))])o))in Go.
 unfold RadixArgumentFlow.tree in Go;rewrite !rename_twice,Sh.ground,!abytes,!ground in Go;change(fun s=>fromA(RadixArgumentHost.fromO s))with fromO in Go;
 change(sub_term(fun _:unit=>o)(rename fromO(O.owned w 0 x)))with(sub_term(fun _:unit=>o)(owned w 0 x)) in Go;rewrite oterm in Go;exact Go. Qed.
Lemma tick {U:Set} w i b(o:term label U):i<2^w->W.path pos table(equation(bytes(digits w i))(oz(O.Tick b)[o]))(2*w+1)(2*w+1)
 (equation(oz O.Digits[bytes(digits w i);bytes(digits w(i+Nat.b2n b))])o).
Proof. intro Fit;pose proof(@O.tick unit(digits w i)b(var tt))as E;unfold O.timing in E;rewrite digits_length,digits_number in E by assumption;
 pose proof(@transfer _ _ _ fromO(fun _:unit=>o)O.pos O.table RadixArgumentHost.opol ohit _ _ _ _ E)as Go.
 change(W.path pos table(equation(sub_term(fun _:unit=>o)(bytes(digits w i)))(oz(O.Tick b)[o]))(2*w+1)(2*w+1)
 (equation(oz O.Digits[sub_term(fun _:unit=>o)(bytes(digits w i));sub_term(fun _:unit=>o)(bytes(digits w(i+Nat.b2n b)))])o))in Go;now rewrite !ground in Go. Qed.
Lemma clear {U:Set} bs(a o:term label U):W.path pos table(equation(bytes bs)(c Clear[a;o]))(S(length bs))(S(length bs))(equation a o).
Proof. induction bs as[|b bs IH];[apply W.one,W.firing;reflexivity|].
 cbn[length];eapply W.step with(v:=1)(n:=S(length bs))(w:=S(length bs));[destruct b;apply W.firing;reflexivity|exact IH]. Qed.
Lemma stock {U V0:Set}(f:U->term label V0)w ds:sub_term f(rename installed(@P.slots U w ds(P.c P.Nil[])))=slots w ds.
Proof. induction ds as[|[b i]ds IH];[reflexivity|];cbn[P.slots slots P.c rename sub_term map];unfold P.bytes;rewrite rename_twice;
 change(fun s=>installed(P.K s))with fromO;change(sub_term f(rename fromO(O.bytes(digits w i))))with(sub_term f(bytes(digits w i)));now rewrite ground,IH. Qed.
Definition collecting {U:Set} w x(o:term label U):=equation(pick(P.Push File)[owned w 0 x;pick P.Stop[]])(pick P.Resume[pick P.Nil[];o]).
Lemma collect {U:Set} w x lib(o:term label U):logical x=CompactRecords.library_node lib->exists d,W.path pos table(collecting w x o)d d(equation(slots w(RadixPoolSites.file_at lib 0))o)/\d<=P.load w x+1.
Proof. intro Shape;destruct(@P.file unit w x lib(var tt) Shape)as[d[E Cost]];pose proof(@transfer _ _ _ installed(fun _:unit=>o)P.pos P.table polarity pick_hit _ _ _ _ E)as Go.
 change(W.path pos table(equation(pick(P.Push File)[sub_term(fun _:unit=>o)(rename installed(P.tree w 0 x));pick P.Stop[]])(pick P.Resume[pick P.Nil[];o]))d d
 (equation(sub_term(fun _:unit=>o)(rename installed(P.slots w(RadixPoolSites.file_at lib 0)(P.c P.Nil[]))))o))in Go.
 unfold P.tree in Go;rewrite rename_twice in Go;change(fun s=>installed(P.K s))with fromO in Go;change(sub_term(fun _:unit=>o)(rename fromO(O.owned w 0 x)))with(sub_term(fun _:unit=>o)(owned w 0 x))in Go;
 rewrite oterm,stock in Go;exists d;auto. Qed.
Print Assumptions collect.
