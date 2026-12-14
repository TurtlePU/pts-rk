From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixOperandPorts RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixOperandPorts.
Module W:=RadixBackendWire.
Inductive cmd:Set:=Clone|Pair|BitBack(b:bool)|Frame(s:R.small)(d i:T.degree).
Inductive symbol:Set:=Keep(k:P.symbol)|C(c:cmd).
Definition pos k:=match k with Keep s=>P.pos s|C Pair=>true|_=>false end.
Definition aux k:=match k with Keep s=>P.aux s|C Pair=>2|C(Frame _ d i)=>S(T.width d+T.width i)|_=>1 end.
Definition up i:=match i with T.Zero=>T.One|T.One=>T.Two|T.Two=>T.Three|_=>T.Four end.
Definition v:=@var symbol nat.
Definition c {A:Set} k(xs:list(term symbol A)):=node(C k)xs.
Definition pair {A:Set}(a b o:term symbol A):=equation(c Pair[a;b])o.
Definition frame s d i:graph symbol nat:=
 let k:=T.width d in let used:=T.width i in
 let l:=map v(seq 2 used)++[v 0] in let r:=map v(seq(2+used)used)++[v 1] in
 let base:=2+2*used in let tail:=map v(seq(S base)(k-S used)) in let o:=v(2+k+used)in
 if used=?k then pair(node(Keep(P.Syn s d))l)(node(Keep(P.Syn s d))r)o else
 equation(v base)(c Clone[c(Frame s d(up i))(l++r++tail++[o])]).
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Keep P.End,C Clone=>Some(pair(node(Keep P.End)[])(node(Keep P.End)[])(v 0))
 |Keep(P.Bit b),C Clone=>Some(equation(v 0)(c Clone[c(BitBack b)[v 1]]))
 |C Pair,C(BitBack b)=>Some(pair(node(Keep(P.Bit b))[v 0])(node(Keep(P.Bit b))[v 1])(v 2))
 |Keep(P.Syn s d),C Clone=>Some(equation(v 0)(c Clone[c(Frame s d T.Zero)(map v(seq 1(S(T.width d))))]))
 |C Pair,C(Frame s d i)=>if T.width i<=?T.width d then Some(frame s d i)else None
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?4)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as [p|p],n as [n|n];destruct p,n;try reflexivity;
 repeat match goal with d:T.degree|-_=>destruct d end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 4.
Proof. intros p n g E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P0 N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition raw {A:Set}(t:term P.symbol A):=rename Keep t.
Definition cloning {A:Set}(t:term P.symbol A)(o:term symbol A):=equation(raw t)(c Clone[o]).
Definition outcome {A:Set}(t:term P.symbol A)(o:term symbol A):=pair(raw t)(raw t)o.
Definition charge(bs:list bool):=2*length bs+1.
Lemma word {A:Set} bs(o:term symbol A):W.path pos table(cloning(P.word bs)o)(charge bs)(charge bs)(outcome(P.word bs)o).
Proof. revert o;induction bs as [|b bs IH];intro o.
 - apply W.one,W.firing;reflexivity.
 - replace (charge(b::bs))with(1+(charge bs+1))by(unfold charge;cbn;lia).
   eapply W.step;[apply W.firing;reflexivity|]. eapply W.link;[apply IH|apply W.one,W.firing;reflexivity].
Qed.
Fixpoint fee(x:ast):=match x with N0 _ v=>1+(charge v+1)|N1 _ v a=>1+(charge v+(1+(fee a+1)))
 |N2 _ v a b=>1+(charge v+(1+(fee a+(1+(fee b+1)))))
 |N3 _ v a b c=>1+(charge v+(1+(fee a+(1+(fee b+(1+(fee c+1)))))))
 |N4 _ v a b c d=>1+(charge v+(1+(fee a+(1+(fee b+(1+(fee c+(1+(fee d+1)))))))))end.
Theorem copy {A:Set} x:forall(o:term symbol A),W.path pos table(cloning(P.tree x)o)(fee x)(fee x)(outcome(P.tree x)o).
Proof. induction x;intro o;cbn [fee]. all:eapply W.step;[apply W.firing;reflexivity|].
 all:eapply W.link;[apply word|].
 all:repeat first [apply W.one,W.firing;reflexivity|eapply W.step;[apply W.firing;reflexivity|];
   eapply W.link;[first[apply IHx|apply IHx1|apply IHx2|apply IHx3|apply IHx4]|]].
Qed.
Lemma budget {A:Set} x:fee x+1=2*agents(@drawing A x).
Proof. induction x;unfold charge in *;cbn [fee drawing T.make agents map fold_right];unfold charge;rewrite T.word_agents;lia. Qed.
Print Assumptions copy.
