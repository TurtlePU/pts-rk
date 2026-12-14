From Stdlib Require Import Arith.Wf_nat Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Visit(m:role)|Erase|Resume|Push(m:role)|Stop|Saved(b:bool)|Nil.
Inductive symbol:Set:=Syn(s:R.small)(d:T.degree)|End|Bit(b:bool)|C(k:cmd).
Definition pos k:=match k with C(Visit _)|C Erase|C Resume=>false|_=>true end.
Definition aux k:=match k with Syn _ d=>S(T.width d)|End|C Stop|C Nil=>0|Bit _=>1|C(Visit _)|C Erase=>3|C _=>2 end.
Definition ctl {A:Set} k(xs:list(term symbol A)):=node(C k)xs.
Definition v:=@var symbol nat.
Definition push {A:Set}(xs:list(role*term symbol A))(tail:term symbol A):=fold_right(fun e t=>ctl(Push(fst e))[snd e;t])tail xs.
Definition children {A:Set} m s (xs:list(term symbol A)):=direction m(combine(map(child m(F.tag_of s))(seq 0(length xs)))xs).
Definition action {A:Set} s d m(w:term symbol A)ks rest acc o:graph symbol A:=match m with
 |Take b=>equation rest(ctl Resume[ctl(Saved b)[node(Syn s d)(w::ks);acc];o])
 |_=>equation w(ctl Erase[push(children m s ks)rest;acc;o]) end.
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Syn s d,C(Visit m)=>let k:=T.width d in Some(action s d m(v 0)(map v(seq 1 k))(v(S k))(v(S(S k)))(v(S(S(S k)))))
 |Bit _,C Erase=>Some(equation(v 0)(ctl Erase[v 1;v 2;v 3]))
 |End,C Erase=>Some(equation(v 0)(ctl Resume[v 1;v 2]))
 |C(Push m),C Resume=>Some(equation(v 0)(ctl(Visit m)[v 1;v 2;v 3]))
 |C Stop,C Resume=>Some(equation(v 0)(v 1))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?7)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p,n;try destruct k;try destruct k0;try reflexivity.
 all:repeat match goal with d:T.degree|-_=>destruct d|m:role|-_=>destruct m end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 7.
Proof. intros p n g E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Fixpoint word {A:Set}(bs:list bool):term symbol A:=match bs with []=>node End[]|b::tl=>node(Bit b)[word tl]end.
Fixpoint tree {A:Set}(x:ast):term symbol A:=match x with
 |N0 s v=>node(Syn s T.Zero)[word v]|N1 s v a=>node(Syn s T.One)[word v;tree a]
 |N2 s v a b=>node(Syn s T.Two)[word v;tree a;tree b]|N3 s v a b c=>node(Syn s T.Three)[word v;tree a;tree b;tree c]
 |N4 s v a b c d=>node(Syn s T.Four)[word v;tree a;tree b;tree c;tree d]end.
Fixpoint saved {A:Set}(xs:list picked)(tl:term symbol A):term symbol A:=match xs with
 |[]=>tl|(b,e)::es=>ctl(Saved b)[tree e;saved es tl]end.
Definition begin {A:Set} x m(rest acc o:term symbol A):=equation(tree x)(ctl(Visit m)[rest;acc;o]).
Definition returned {A:Set}(rest acc o:term symbol A):=equation rest(ctl Resume[acc;o]).
Lemma clean {A:Set} bs(rest acc o:term symbol A):
 RadixBackendWire.path pos table(equation(word bs)(ctl Erase[rest;acc;o]))(1+length bs)(1+length bs)(returned rest acc o).
Proof. induction bs;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|eapply RadixBackendWire.step;[apply RadixBackendWire.firing;reflexivity|exact IHbs]]. Qed.
Definition queue {A:Set}(qs:list(role*ast))(rest:term symbol A):=push(map(fun e=>(fst e,tree(snd e)))qs)rest.
Lemma enter {A:Set} x m(rest acc o:term symbol A):
 RadixBackendWire.hit pos table(begin x m rest acc o)1(match m with
 |Take b=>returned rest(ctl(Saved b)[tree x;acc])o|_=>
 equation(word(arg x))(ctl Erase[queue(jobs m x)rest;acc;o])end).
Proof. destruct x,m;apply RadixBackendWire.firing;reflexivity. Qed.
Lemma resume {A:Set} m x full(rest acc o:term symbol A):
 RadixBackendWire.hit pos table(returned(queue((m,x)::full)rest)acc o)1(begin x m(queue full rest)acc o).
Proof. apply RadixBackendWire.firing;reflexivity. Qed.
Fixpoint weight(x:ast):nat:=1+length(arg x)+match x with
 |N0 _ _=>0|N1 _ _ a=>weight a|N2 _ _ a b=>weight a+weight b|N3 _ _ a b c=>weight a+weight b+weight c
 |N4 _ _ a b c d=>weight a+weight b+weight c+weight d end.
Definition pending(qs:list(role*ast)):=fold_right(fun e k=>weight(snd e)+k)0 qs.
Fixpoint execute(qs:list(role*ast))(acc:list picked):list picked:=match qs with
 |[]=>acc|(m,x)::rest=>execute rest(choose m x acc)end.
Lemma child_jobs x m a:(forall b,m<>Take b)->execute(jobs m x)a=choose m x a.
Proof. destruct x,m;cbn [jobs direction children kids ahead tag execute choose seq map combine length rev List.app];
 intros N;try reflexivity;exfalso;eapply N;reflexivity. Qed.
Lemma job_weight x m:pending(jobs m x)+1+length(arg x)=weight x.
Proof. destruct x,m;cbn [pending jobs direction children kids ahead tag seq map combine length rev List.app fold_right snd weight];lia. Qed.
Lemma queue_nil {A:Set}(r:term symbol A):queue [] r=r. Proof. reflexivity. Qed.
Print Assumptions signature.
Lemma queue_app {A:Set} xs ys(rest:term symbol A):queue(xs++ys)rest=queue xs(queue ys rest).
Proof. induction xs as [|[m x]xs IH];[reflexivity|cbn [List.app];change(ctl(Push m)[tree x;queue(xs++ys)rest]=ctl(Push m)[tree x;queue xs(queue ys rest)]);now rewrite IH]. Qed.
Lemma execute_app xs ys:forall acc,execute(xs++ys)acc=execute ys(execute xs acc).
Proof. induction xs as [|[m x]xs IH];intro;cbn [List.app execute];auto. Qed.
Lemma pending_app xs ys:pending(xs++ys)=pending xs+pending ys.
Proof. unfold pending;induction xs;cbn;lia. Qed.
Lemma work_positive x:0<weight x. Proof. destruct x;cbn [weight];lia. Qed.
Lemma normal m:(forall b,m<>Take b)->forall x (A:Set)(rest acc o:term symbol A),
 RadixBackendWire.hit pos table(begin x m rest acc o)1(equation(word(arg x))(ctl Erase[queue(jobs m x)rest;acc;o])).
Proof. destruct m;intros N x A r a o;try exact(enter x File r a o);try exact(enter x ProofTerm r a o);try exact(enter x Statement r a o);try exact(enter x Drop r a o);exfalso;eapply N;reflexivity. Qed.
Lemma take_choose b x acc:choose(Take b)x acc=(b,x)::acc.
Proof. destruct x;reflexivity. Qed.
Lemma divide m:(exists b,m=Take b) \/ (forall b,m<>Take b).
Proof. destruct m;try (right;discriminate);left;eauto. Qed.
Theorem tasks {A:Set}(qs:list(role*ast))(rest tl o:term symbol A):forall acc,exists d,
 RadixBackendWire.path pos table(returned(queue qs rest)(saved acc tl)o)d d(returned rest(saved(execute qs acc)tl)o) /\ d<=3*pending qs.
Proof.
 remember(pending qs)as n eqn:N;revert qs N;induction n as [n IH]using lt_wf_ind;intros [|[m x]qs] N acc.
 - exists 0;split;[constructor|lia].
 - change(n=weight x+pending qs)in N. pose proof(work_positive x)as Pos;pose proof(job_weight x m) as Cost.
   destruct(divide m)as [[b ->]|F].
   + destruct (IH (pending qs) ltac:(lia) qs eq_refl ((b,x)::acc))as [d [Tail B]].
      exists(1+(1+d));split;[|lia].
      eapply RadixBackendWire.step;[apply resume|];eapply RadixBackendWire.step;[apply(enter x (Take b))|].
      cbn [execute];rewrite take_choose;exact Tail.
   + assert(L:pending(jobs m x++qs)<n)by(rewrite pending_app;lia).
     destruct(IH _ L _ eq_refl acc)as [d [Tail B]].
     rewrite queue_app,execute_app,(@child_jobs x m acc F) in Tail;rewrite pending_app in B.
     exists(1+(1+((1+length(arg x))+d)));split;[|lia].
     eapply RadixBackendWire.step;[apply resume|];eapply RadixBackendWire.step;[apply(normal F)|].
     eapply RadixBackendWire.link;[apply clean|exact Tail].
Qed.
Theorem file_scan {A:Set} x(o:term symbol A):exists d,
 RadixBackendWire.path pos table(begin x File(ctl Stop[])(ctl Nil[])o)d d(equation(saved(choose File x [])(ctl Nil[]))o) /\ d<=3*weight x.
Proof.
 destruct(@tasks A(jobs File x)(ctl Stop[])(ctl Nil[])o [])as [d [Tasks B]].
 rewrite (@child_jobs x File [] ltac:(intros;discriminate)) in Tasks;pose proof(job_weight x File)as Cost.
 exists(1+((1+length(arg x))+(d+1)));split;[|lia].
 eapply RadixBackendWire.step;[apply(enter x File)|];eapply RadixBackendWire.link;[apply clean|].
 eapply RadixBackendWire.link;[exact Tasks|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity].
Qed.
Print Assumptions file_scan.
