From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOperandEvents.
From PTSrk.ExplicitPTS.research Require RadixOperandPorts RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixOperandPorts. Module W:=RadixBackendWire.
Inductive cmd:Set:=Scan|Visit(mark:bool)|Resume|Next|Right(mark shift:bool)|Exit|Row(k:form)|Shift(enter:bool)|EndEvents.
Inductive symbol:Set:=Keep(k:P.symbol)|C(c:cmd).
Definition pos k:=match k with Keep s=>P.pos s|C Scan|C(Visit _)|C Resume=>false|_=>true end.
Definition aux k:=match k with Keep s=>P.aux s|C Scan|C Resume|C(Right _ _)|C(Row _)=>2|C(Visit _)=>3|C EndEvents=>0|_=>1 end.
Definition v:=@var symbol nat.
Definition c {A:Set} k(xs:list(term symbol A)):=node(C k)xs.
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Keep(P.C P.Nil),C Scan=>Some(equation(v 0)(v 1))
 |Keep(P.C(P.Saved b)),C Scan=>Some(equation(v 0)(c(Visit b)[c Next[v 1];v 2;v 3]))
 |Keep(P.Syn s T.Zero),C(Visit b)=>Some(equation(v 1)(c Resume[c(Row(atomic b s))[v 0;v 2];v 3]))
 |Keep(P.Syn s T.Two),C(Visit b)=>let o:=operator s in Some(equation(v 1)(c(Visit b)[c(Right b(binding b o))[v 2;v 3];c(Row(Operator o))[v 0;v 4];v 5]))
 |C Next,C Resume=>Some(equation(v 0)(c Scan[v 1;v 2]))
 |C(Right b false),C Resume=>Some(equation(v 0)(c(Visit b)[v 1;v 2;v 3]))
 |C(Right b true),C Resume=>Some(equation(v 0)(c(Visit b)[c Exit[v 1];c(Shift true)[v 2];v 3]))
 |C Exit,C Resume=>Some(equation(v 0)(c Resume[c(Shift false)[v 1];v 2]))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?4)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as [p|p],n as [n|n];try (destruct p,n;destruct d;reflexivity);destruct p,n;try reflexivity;
 repeat match goal with d:T.degree|-_=>destruct d|k:P.cmd|-_=>destruct k|b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 4.
Proof. intros p n g E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P0 N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition raw {A:Set} x:=rename Keep(@P.tree A x).
Definition tape {A:Set}(xs:list event)(tl:term symbol A):=fold_right (fun e t=>match e with
 |Move b=>c(Shift b)[t]|Atom k v=>c(Row k)[rename Keep(P.word v);t]end)tl xs.
Definition begin {A:Set} b x(rest acc o:term symbol A):=equation(raw x)(c(Visit b)[rest;acc;o]).
Definition returned {A:Set}(rest acc o:term symbol A):=equation rest(c Resume[acc;o]).
Inductive regular:ast->Prop:=leaf s v:regular(N0 s v)|fork s v x y:regular x->regular y->regular(N2 s v x y).
Lemma raw_regular x:forall t,logical x=CompactRecords.raw_node t->regular x.
Proof. induction x;intros t;destruct t;cbn [logical CompactRecords.raw_node];intro H;try discriminate;constructor;
 injection H as _ L R0;[eapply IHx1|eapply IHx2];eassumption. Qed.
Fixpoint fee b x:=match x with N0 _ _=>1|N2 s _ l r=>
 1+(fee b l+(1+(fee b r+(if binding b(operator s)then 1 else 0))))|_=>0 end.
Theorem walk {A:Set} x:regular x->forall b es(rest tl o:term symbol A),
 W.path pos table(begin b x rest(tape es tl)o)(fee b x)(fee b x)(returned rest(tape(emit b x es)tl)o).
Proof. induction 1;intros;cbn [fee emit].
 - apply W.one,W.firing;reflexivity.
 - eapply W.step;[apply W.firing;reflexivity|]. set(q:=Atom(Operator(operator s))v0::es);eapply W.link;[apply (IHregular1 b q _ tl o)|].
   destruct(binding b(operator s))eqn:R0.
   + eapply W.step;[apply W.firing;reflexivity|]. eapply W.link;[apply (IHregular2 b (Move true::emit b x q) _ tl o)|apply W.one,W.firing;reflexivity].
   + eapply W.step;[apply W.firing;reflexivity|]. eapply W.link;[apply (IHregular2 b (emit b x q) _ tl o)|constructor].
Qed.
Definition drawn {A:Set} ps:=rename Keep(P.saved ps (@P.ctl A P.Nil[])).
Definition batch {A:Set} ps es(tl o:term symbol A):=equation(drawn ps)(c Scan[tape es tl;o]).
Fixpoint fees(ps:list picked):=match ps with []=>1|(b,x)::xs=>1+(fee b x+(1+fees xs))end.
Theorem walk_forest {A:Set} ps:Forall(fun p=>regular(snd p))ps->forall es(tl o:term symbol A),
 W.path pos table(batch ps es tl o)(fees ps)(fees ps)(equation(tape(forest ps es)tl)o).
Proof. induction 1 as [|[b x] ps H T0 IH];intros;[apply W.one,W.firing;reflexivity|];cbn [fees forest];eapply W.step;[apply W.firing;reflexivity|].
 eapply W.link;[apply (walk H b es _ tl o)|];eapply W.step;[apply W.firing;reflexivity|apply IH]. Qed.
Print Assumptions walk_forest.
