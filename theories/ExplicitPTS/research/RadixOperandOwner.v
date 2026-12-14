From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortTrace RAMPortInjection RAMPortRuleIntegrity NetNativeRules NetPortNative CompactRecords.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOperandScalar.
From PTSrk.ExplicitPTS.research Require RadixOperandPorts RadixBackendWire RadixOperandTokenSafe.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixOperandPorts. Module W:=RadixBackendWire. Module Bounds:=RadixOperandTokenSafe.
Inductive cmd:Set:=Assign|Tick(carry:bool)|Digits|Back(b c:bool)|Begin(s:R.small)(d:T.degree)|Done
 |Frame(s:R.small)(d i:T.degree)|Owned(s:R.small)(d:T.degree).
Inductive symbol:Set:=Keep(k:P.symbol)|C(c:cmd).
Definition pos k:=match k with Keep s=>P.pos s|C Digits|C Done|C(Owned _ _)=>true|_=>false end.
Definition aux k:=match k with Keep s=>P.aux s|C(Tick _)|C(Back _ _)=>1|C(Begin _ d)|C(Owned _ d)=>2+T.width d
 |C(Frame _ d _)=>S(S(T.width d))|_=>2 end.
Definition ctl {A:Set} k(xs:list(term symbol A)):=node(C k)xs.
Definition v:=@var symbol nat.
Definition next i:=match i with T.Zero=>T.One|T.One=>T.Two|T.Two=>T.Three|_=>T.Four end.
Definition kids {A:Set} s d i (owner arg:term symbol A)(ready todo:list(term symbol A))(counter o:term symbol A):graph symbol A:=
 match todo with []=>equation(ctl Done[ctl(Owned s d)(owner::arg::ready);counter])o
 |t::rest=>equation t(ctl Assign[counter;ctl(Frame s d i)(owner::arg::ready++rest++[o])])end.
Definition resumed s d i:graph symbol nat:=let count:=T.width i in let k:=T.width d in
 let ready:=map v(seq 4 count)++[v 0]in let todo:=map v(seq(4+count)(k-S count))in
 kids s d (next i)(v 2)(v 3)ready todo(v 1)(v(k+3)).
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Keep(P.Syn s d),C Assign=>let k:=T.width d in
 Some(equation(v(S k))(ctl(Tick true)[ctl(Begin s d)(v 0::map v(seq 1 k)++[v(2+k)])]))
 |Keep(P.Bit b),C(Tick c)=>Some(equation(v 0)(ctl(Tick(c&&b))[ctl(Back b(xorb b c))[v 1]]))
 |Keep P.End,C(Tick _)=>Some(equation(ctl Digits[node(Keep P.End)[];node(Keep P.End)[]])(v 0))
 |C Digits,C(Back x y)=>Some(equation(ctl Digits[node(Keep(P.Bit x))[v 0];node(Keep(P.Bit y))[v 1]])(v 2))
 |C Digits,C(Begin s d)=>Some(kids s d T.Zero(v 0)(v 2)[](map v(seq 3(T.width d)))(v 1)(v(3+T.width d)))
 |C Done,C(Frame s d i)=>if T.width i <? T.width d then Some(resumed s d i)else None
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?4)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as [p|p],n as [n|n];destruct p,n;try reflexivity;
 repeat match goal with d:T.degree|-_=>destruct d end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 4.
Proof. intros p n g E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P0 N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition bytes {A:Set} bs:term symbol A:=rename Keep(P.word bs).
Definition source {A:Set} x:term symbol A:=rename Keep(P.tree x).
Lemma canon bs:digits(length bs)(number bs)=bs.
Proof. induction bs;[reflexivity|];change(digits(S(length bs))(bitnum a(number bs))=a::bs);rewrite digits_bit,IHbs;reflexivity. Qed.
Definition timing(bs:list bool):=2*length bs+1.
Lemma tick {A:Set} bs:forall carry(o:term symbol A),W.path pos table(equation(bytes bs)(ctl(Tick carry)[o]))(timing bs)(timing bs)
 (equation(ctl Digits[bytes bs;bytes(digits(length bs)(number bs+Nat.b2n carry))])o).
Proof. induction bs as [|x bs IH];intros;[apply W.one,W.firing;reflexivity|].
 replace(timing(x::bs))with(1+(timing bs+1))by(unfold timing;cbn [length];lia).
 change(number(x::bs))with(bitnum x(number bs));replace(bitnum x(number bs)+Nat.b2n carry)
 with(bitnum(xorb x carry)(number bs+Nat.b2n(carry&&x)))by(destruct x,carry;unfold bitnum;cbn;lia).
 cbn [length];rewrite digits_bit;eapply W.step;[apply W.firing;reflexivity|];eapply W.link;[apply IH|apply W.one,W.firing;reflexivity].
Qed.
Definition row {A:Set} w i s d v (kids:list(term symbol A)):=ctl(Owned s d)(bytes(digits w i)::bytes v::kids).
Fixpoint owned {A:Set} w i (x:ast):term symbol A:=match x with
 |N0 s v=>row w i s T.Zero v[]|N1 s v a=>row w i s T.One v[owned w(S i)a]
 |N2 s v a b=>row w i s T.Two v[owned w(S i)a;owned w(S i+Bounds.nodes a)b]
 |N3 s v a b c=>row w i s T.Three v[owned w(S i)a;owned w(S i+Bounds.nodes a)b;owned w(S i+Bounds.nodes a+Bounds.nodes b)c]
 |N4 s v a b c d=>row w i s T.Four v[owned w(S i)a;owned w(S i+Bounds.nodes a)b;owned w(S i+Bounds.nodes a+Bounds.nodes b)c;owned w(S i+Bounds.nodes a+Bounds.nodes b+Bounds.nodes c)d] end.
Definition begin {A:Set} w i x(o:term symbol A):=equation(source x)(ctl Assign[bytes(digits w i);o]).
Definition completed {A:Set} w i x(o:term symbol A):=equation(ctl Done[owned w i x;bytes(digits w(i+Bounds.nodes x))])o.
Definition here w:=1+(2*w+1+1).
Fixpoint fee w x:=here w+match x with N0 _ _=>0|N1 _ _ a=>fee w a+1
 |N2 _ _ a b=>fee w a+(1+(fee w b+1))
 |N3 _ _ a b c=>fee w a+(1+(fee w b+(1+(fee w c+1))))
 |N4 _ _ a b c d=>fee w a+(1+(fee w b+(1+(fee w c+(1+(fee w d+1))))))end.
Definition tagid x:=match x with N0 s _|N1 s _ _|N2 s _ _ _|N3 s _ _ _ _|N4 s _ _ _ _ _=>s end.
Definition degree x:=match x with N0 _ _=>T.Zero|N1 _ _ _=>T.One|N2 _ _ _ _=>T.Two|N3 _ _ _ _ _=>T.Three|N4 _ _ _ _ _ _=>T.Four end.
Definition children {A:Set} x:=map (@source A)(RadixOperandForest.kids x).
Lemma enter {A:Set} w i x(o:term symbol A):i<2^w->
 W.path pos table(begin w i x o)(here w)(here w)
 (kids(tagid x)(degree x) T.Zero(bytes(digits w i))(bytes(arg x))[](children x)(bytes(digits w(S i)))o).
Proof. intro Small;unfold here;set(k:=ctl(Begin(tagid x)(degree x))(bytes(arg x)::children x++[o])).
 eapply W.step with(u:=equation(bytes(digits w i))(ctl(Tick true)[k]));[destruct x;apply W.firing;reflexivity|].
 pose proof(@tick A(digits w i)true k)as R;unfold timing in R;rewrite digits_length,digits_number in R by assumption;
 change(Nat.b2n true)with 1 in R;replace(i+1)with(S i)in R by lia;
 eapply W.link;[exact R|destruct x;apply W.one,W.firing;reflexivity].
Qed.
Lemma positive x:0<Bounds.nodes x. Proof. destruct x;unfold Bounds.nodes;cbn [logical CompactRecords.nodes];lia. Qed.
Theorem number_source {A:Set} w x:forall i(o:term symbol A),i+Bounds.nodes x<=2^w->
 W.path pos table(begin w i x o)(fee w x)(fee w x)(completed w i x o).
Proof.
 induction x;intros i o Limit.
 all:cbn [fee];eapply W.link;[apply enter;unfold Bounds.nodes in Limit;cbn [logical CompactRecords.nodes]in Limit;lia|].
 all:unfold completed;cbn [owned];unfold Bounds.nodes at 1 in Limit;cbn [logical CompactRecords.nodes]in Limit.
 - replace(i+Bounds.nodes(N0 s v0))with(S i)by(unfold Bounds.nodes;cbn;lia);constructor.
 - replace(i+Bounds.nodes(N1 s v0 x))with(S i+Bounds.nodes x)by(unfold Bounds.nodes;cbn;lia).
   eapply W.link;[apply IHx;unfold Bounds.nodes;lia|apply W.one,W.firing;reflexivity].
 - replace(i+Bounds.nodes(N2 s v0 x1 x2))with(S i+Bounds.nodes x1+Bounds.nodes x2)by(unfold Bounds.nodes;cbn;lia).
   eapply W.link;[apply IHx1;unfold Bounds.nodes;lia|]. eapply W.step;[apply W.firing;reflexivity|].
   eapply W.link;[apply IHx2;unfold Bounds.nodes;lia|apply W.one,W.firing;reflexivity].
 - replace(i+Bounds.nodes(N3 s v0 x1 x2 x3))with(S i+Bounds.nodes x1+Bounds.nodes x2+Bounds.nodes x3)by(unfold Bounds.nodes;cbn;lia).
   eapply W.link;[apply IHx1;unfold Bounds.nodes;lia|]. eapply W.step;[apply W.firing;reflexivity|].
   eapply W.link;[apply IHx2;unfold Bounds.nodes;lia|]. eapply W.step;[apply W.firing;reflexivity|].
   eapply W.link;[apply IHx3;unfold Bounds.nodes;lia|apply W.one,W.firing;reflexivity].
 - replace(i+Bounds.nodes(N4 s v0 x1 x2 x3 x4))with(S i+Bounds.nodes x1+Bounds.nodes x2+Bounds.nodes x3+Bounds.nodes x4)by(unfold Bounds.nodes;cbn;lia).
   eapply W.link;[apply IHx1;unfold Bounds.nodes;lia|]. eapply W.step;[apply W.firing;reflexivity|].
   eapply W.link;[apply IHx2;unfold Bounds.nodes;lia|]. eapply W.step;[apply W.firing;reflexivity|].
   eapply W.link;[apply IHx3;unfold Bounds.nodes;lia|]. eapply W.step;[apply W.firing;reflexivity|].
   eapply W.link;[apply IHx4;unfold Bounds.nodes;lia|apply W.one,W.firing;reflexivity].
Qed.
Lemma cost w x:fee w x+1=(2*w+4)*Bounds.nodes x.
Proof. induction x;unfold Bounds.nodes in *;cbn [logical CompactRecords.nodes fee]in *;unfold here;rewrite ?Nat.mul_succ_r,?Nat.mul_1_r,!Nat.mul_add_distr_l||idtac;repeat rewrite Nat.mul_add_distr_l;lia. Qed.
Print Assumptions number_source.
