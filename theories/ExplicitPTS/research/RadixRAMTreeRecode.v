From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive ctl:Set:=Visit|Unary(h:NetWords.head)|Second|Join|Returned.
Inductive label:Set:=Input(h:NetWords.head)|Output(h:NetWords.head)|Control(c:ctl).
Definition pos s:=match s with Control Returned=>true|Control _=>false|_=>true end.
Definition aux s:=match s with Input h|Output h=>NetWords.arity h|Control Join|Control Second=>2|_=>1 end.
Definition v:=@var label nat.
Definition visit {A:Set} x(o:term label A):=equation x(node(Control Visit)[o]).
Definition got {A:Set} x(o:term label A):=equation(node(Control Returned)[x])o.
Definition table(p n:label):option(graph label nat):=match p,n with
 |Input NetWords.E,Control Visit=>Some(got(node(Output NetWords.E)[])(v 0))
 |Input NetWords.B,Control Visit=>Some(got(node(Output NetWords.B)[])(v 0))
 |Input(NetWords.Digit b),Control Visit=>Some(visit(v 0)(node(Control(Unary(NetWords.Digit b)))[v 1]))
 |Input NetWords.L,Control Visit=>Some(visit(v 0)(node(Control(Unary NetWords.L))[v 1]))
 |Input NetWords.F,Control Visit=>Some(visit(v 0)(node(Control Second)[v 1;v 2]))
 |Control Returned,Control(Unary(NetWords.Digit b))=>Some(got(node(Output(NetWords.Digit b))[v 0])(v 1))
 |Control Returned,Control(Unary NetWords.L)=>Some(got(node(Output NetWords.L)[v 0])(v 1))
 |Control Returned,Control Second=>Some(visit(v 1)(node(Control Join)[v 0;v 2]))
 |Control Returned,Control Join=>Some(got(node(Output NetWords.F)[v 1;v 0])(v 2))|_,_=>None end.
Definition checked p n:=match table p n with Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?4)|None=>true end.
Lemma bounded p n:checked p n=true. Proof. destruct p,n;try destruct c;try destruct c0;try destruct h;try destruct h0;try destruct b;try destruct b0;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 4.
Proof. intros p n g Eq;pose proof(bounded p n)as H;unfold checked in H;rewrite Eq,!andb_true_iff,negb_true_iff,Nat.leb_le in H;destruct H as[[[[[P N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Definition physical {A:Set} tag t:=@datum label tag A(fun _=>node(tag NetWords.E)[])t.
Lemma digits {A:Set} bs:forall(o:term label A),RadixBackendWire.path pos table(visit(physical Input(stream bs))o)(1+2*length bs)(1+2*length bs)(got(physical Output(stream bs))o).
Proof. induction bs;intro o;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn;lia);eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[apply IHbs|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]]. Qed.
Lemma stream_agents bs:NetWords.agents(stream bs)=S(length bs). Proof. induction bs;cbn;congruence. Qed.
Definition record t:=t=Blank\/exists bs,t=stream bs.
Lemma convert {A:Set} h t:regular h t->Forall record(words t)->forall(o:term label A),exists n,RadixBackendWire.path pos table(visit(physical Input t)o)n n(got(physical Output t)o)/\n<=3*NetWords.agents t.
Proof. intro Tree;induction Tree as[x|h l r L Il R Ir];intros Form o;cbn[words]in Form.
 - inversion Form as[|? ? Tag Nil];subst;destruct Tag as[->|[bs ->]].
   + exists(1+(1+1));split;[eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|cbn;lia].
   + exists(1+((1+2*length bs)+1));split;[eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[apply digits|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|cbn[NetWords.agents];rewrite stream_agents;lia].
 - apply Forall_app in Form as[Left Right];destruct(Il Left(node(Control Second)[physical Input r;o]))as[i[X Xi]],(Ir Right(node(Control Join)[physical Output l;o]))as[j[Y Yj]];
   exists(1+(i+(1+(j+1))));split;[eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[exact X|];eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|];eapply RadixBackendWire.link;[exact Y|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|cbn[NetWords.agents];lia]. Qed.
Lemma legit h t ws:NetWords.words t=map stream ws++repeat Blank(2^h-length ws)->Forall record(NetWords.words t).
Proof. intro H;rewrite H;apply Forall_app;split;[apply Forall_map,Forall_forall;intros x _;now right;exists x|apply Forall_forall;intros x K;apply repeat_spec in K;now left]. Qed.
Print Assumptions convert.
Print Assumptions signature.
Definition heap xs:=fold_right(fun t m=>NetWords.agents t+m)0 xs.
Lemma heap_app l r:heap(l++r)=heap l+heap r. Proof. unfold heap;induction l;cbn [List.app fold_right];lia. Qed.
Lemma skeleton h t:regular h t->NetWords.agents t+1=2*2^h+heap(NetWords.words t).
Proof. induction 1;[cbn;lia|cbn[NetWords.agents NetWords.words Nat.pow];rewrite heap_app;lia]. Qed.
Lemma heap_words w ws:Forall(fun x:list bool=>length x=w)ws->heap(map stream ws)=(w+1)*length ws.
Proof. intro W;unfold heap;induction W;[cbn;lia|cbn[fold_right map length];rewrite stream_agents,H,IHW;nia]. Qed.
Lemma heap_blanks k:heap(repeat Blank k)=k. Proof. unfold heap;induction k;cbn[repeat fold_right NetWords.agents];lia. Qed.
Theorem serial_bank {A:Set} w ws t(o:term label A):let q:=length ws in let h:=Nat.log2_up q in Forall(fun x:list bool=>length x=w)ws->regular h t->NetWords.words t=map stream ws++repeat Blank(2^h-q)->
 exists n,RadixBackendWire.path pos table(visit(physical Input t)o)n n(got(physical Output t)o)/\n<=25*(q+1)*(w+1).
Proof. intros q h Width Tree Cells;destruct(@convert A h t Tree(@legit h t ws Cells)o)as[n[P Cost]];exists n;split;[exact P|];pose proof(skeleton Tree)as N;rewrite Cells,heap_app,(heap_words Width),heap_blanks in N;pose proof(padded_capacity q)as Cap;fold h in Cap;fold q in N;nia. Qed.
Print Assumptions serial_bank.
