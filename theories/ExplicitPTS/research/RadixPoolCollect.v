From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortTrace RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixPoolSites.
From PTSrk.ExplicitPTS.research Require RadixOperandOwner RadixOperandPorts RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module O:=RadixOperandOwner. Module P:=RadixOperandPorts. Module W:=RadixBackendWire.
Inductive cmd:Set:=Visit(m:role)|Erase|Resume|Push(m:role)|Wipe|Stop|Slot(mark:bool)|Nil.
Inductive label:Set:=K(s:O.symbol)|C(s:cmd).
Definition pos k:=match k with K s=>O.pos s|C Stop|C Nil|C Wipe|C(Push _)|C(Slot _)=>true|_=>false end.
Definition aux k:=match k with K s=>O.aux s|C(Visit _)|C Erase=>3|C Nil|C Stop=>0|_=>2 end.
Definition v:=@var label nat.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition push {A:Set}(qs:list(role*term label A))(rest:term label A):=fold_right(fun e t=>c(Push(fst e))[snd e;t])rest qs.
Definition jobs {A:Set} m s (ks:list(term label A)):=direction m(combine (map(child m(F.tag_of s))(seq 0(length ks)))ks).
Definition walk {A:Set}(rest acc o:term label A):=equation rest(c Resume[acc;o]).
Definition action {A:Set} m s (i a:term label A) ks(rest acc o:term label A):=
 let next:=push(jobs m s ks)rest in match m with
 |Take b=>equation a(c Erase[next;c(Slot b)[i;acc];o])
 |_=>equation i(c Erase[c Wipe[a;next];acc;o])end.
Definition table(p n:label):option(graph label nat):= match n,p with
 |K n,K p=>option_map(place K)(O.table p n)
 |C(Visit m),K(O.C(O.Owned s d))=>let k:=T.width d in Some(action m s(v 0)(v 1)(map v(seq 2 k))(v(2+k))(v(3+k))(v(4+k)))
 |C Resume,C(Push m)=>Some(equation(v 0)(c(Visit m)[v 1;v 2;v 3]))
 |C Resume,C Wipe=>Some(equation(v 0)(c Erase[v 1;v 2;v 3]))
 |C Resume,C Stop=>Some(equation(v 0)(v 1))
 |C Erase,K(O.Keep(P.Bit _))=>Some(equation(v 0)(c Erase[v 1;v 2;v 3]))
 |C Erase,K(O.Keep P.End)=>Some(walk(v 0)(v 1)(v 2))
 |_,_=>None end.
Definition checked p n:=match p,n with K _,K _=>true|_,_=>match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end end.
Lemma local p n:checked p n=true.
Proof. destruct p as[[p|p]|p],n as[n|n];try reflexivity;destruct p,n;try reflexivity;repeat match goal with d:T.degree|-_=>destruct d|m:role|-_=>destruct m end;reflexivity. Qed.
Lemma inherited p n:table(K p)(K n)=option_map(place K)(O.table p n). Proof. reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 8.
Proof. intros[p|p][n|n]g E.
 - rewrite inherited in E;destruct(O.table p n)as[z|]eqn:R;try discriminate;injection E as <-;
   destruct(@embedded _ _ K O.pos pos O.aux aux O.table 4 p n z(fun _=>eq_refl)(fun _=>eq_refl)O.signature R)as[L[R'[F[B[A M]]]]];repeat split;try assumption;lia.
 - pose proof(local(K p)(C n))as H;cbn [checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L N] F] B] A] Z];repeat split;auto using conservation,internal_ok.
 - destruct n;discriminate.
 - pose proof(local(C p)(C n))as H;cbn [checked]in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as[[[[[L N] F] B] A] Z];repeat split;auto using conservation,internal_ok.
Qed.
Definition bytes {A:Set} bs:term label A:=rename K(O.bytes bs).
Definition tree {A:Set} w i x:term label A:=rename K(O.owned w i x).
Fixpoint slots {A:Set} w (qs:list site)(tl:term label A):=match qs with []=>tl|(b,i)::rs=>c(Slot b)[bytes(digits w i);slots w rs tl]end.
Definition queue {A:Set} w(qs:list indexed)(r:term label A):=push(map(fun '(m,(i,x))=>(m,tree w i x))qs)r.
Definition begin {A:Set} w m i x(r a o:term label A):=equation(tree w i x)(c(Visit m)[r;a;o]).
Definition first {A:Set} w m i x(r a o:term label A):=let g:=queue w(todo m i x)r in match m with
 |Take b=>equation(bytes(arg x))(c Erase[g;c(Slot b)[bytes(digits w i);a];o])
 |_=>equation(bytes(digits w i))(c Erase[c Wipe[bytes(arg x);g];a;o])end.
Lemma enter {A:Set} w m i x(r a o:term label A):W.hit pos table(begin w m i x r a o)1(first w m i x r a o).
Proof. destruct x,m;apply W.firing;reflexivity. Qed.
Lemma erase {A:Set} bs(r a o:term label A):W.path pos table(equation(bytes bs)(c Erase[r;a;o]))(1+length bs)(1+length bs)(walk r a o).
Proof. induction bs;[apply W.one,W.firing;reflexivity|cbn[length];eapply W.step with(v:=1)(n:=1+length bs)(w:=1+length bs);[apply W.firing;reflexivity|apply IHbs]]. Qed.
Lemma header {A:Set} w m i x qs acc(r tl o:term label A):exists d,W.path pos table(walk(queue w((m,(i,x))::qs)r)(slots w acc tl)o)d d
 (walk(queue w(todo m i x)(queue w qs r))(slots w(atop m i acc)tl)o) /\ d<=w+length(arg x)+5.
Proof. destruct m; eexists;split.
 all:try solve[eapply W.step with(v:=1);[apply W.firing;reflexivity|];eapply W.step with(v:=1);[apply enter|];eapply W.link;[apply erase|];
 eapply W.step with(v:=1);[apply W.firing;reflexivity|apply erase]].
 all:try solve[eapply W.step with(v:=1);[apply W.firing;reflexivity|];eapply W.step with(v:=1);[apply enter|apply erase]].
 all:rewrite ?digits_length;lia.
Qed.
Definition load w x:=(w+5)*O.Bounds.nodes x+P.weight x.
Definition pending w (qs:list indexed):=fold_right(fun e k=>load w(snd(snd e))+k)0 qs.
Lemma queue_app {A:Set} w xs ys(r:term label A):queue w(xs++ys)r=queue w xs(queue w ys r).
Proof. induction xs as[|[m[i x]]xs IH];[reflexivity|change(c(Push m)[tree w i x;queue w(xs++ys)r]=c(Push m)[tree w i x;queue w xs(queue w ys r)]);now rewrite IH]. Qed.
Lemma schedule_app xs:forall ys a,schedule(xs++ys)a=schedule ys(schedule xs a).
Proof. induction xs as[|[m[i x]]xs IH];intros;cbn [List.app schedule];auto. Qed.
Lemma pending_app w xs ys:pending w(xs++ys)=pending w xs+pending w ys.
Proof. unfold pending;induction xs;cbn[List.app fold_right];lia. Qed.
Lemma children_load w m i x:pending w(todo m i x)+(w+6+length(arg x))=load w x.
Proof. destruct x,m;cbn [pending todo kids_at direction ahead length seq map combine rev List.app fold_right fst snd load P.weight arg];
 unfold load,O.Bounds.nodes;cbn[logical P.weight arg CompactRecords.nodes];nia. Qed.
Theorem tasks {A:Set} w qs(r tl o:term label A):forall acc,exists d,W.path pos table(walk(queue w qs r)(slots w acc tl)o)d d
 (walk r(slots w(schedule qs acc)tl)o) /\d<=pending w qs.
Proof. remember(pending w qs)as n eqn:N;revert qs N;induction n as[n IH]using lt_wf_ind;intros[|[m[i x]]qs]N acc.
 - exists 0;split;[constructor|lia].
 - change(n=load w x+pending w qs)in N;pose proof(children_load w m i x)as Load.
   destruct(@header A w m i x qs acc r tl o)as[d[Step C]].
   destruct(IH(pending w(todo m i x++qs))ltac:(rewrite pending_app;lia)(todo m i x++qs)eq_refl(atop m i acc))as[e[Go B]].
   rewrite queue_app,schedule_app,RadixPoolSites.children in Go;rewrite pending_app in B;
   exists(d+e);split;[eapply W.link;[exact Step|exact Go]|lia].
Qed.
Definition input {A:Set} w x(o:term label A):=walk(queue w[(File,(0,x))](c Stop[]))(c Nil[])o.
Definition out {A:Set} w ds(o:term label A):=equation(slots w ds(c Nil[]))o.
Theorem file {A:Set} w x lib(o:term label A):logical x=CompactRecords.library_node lib->exists d,W.path pos table(input w x o)d d(out w(file_at lib 0)o)/\d<=load w x+1.
Proof. intro Shape;destruct(@tasks A w [(File,(0,x))](c Stop[])(c Nil[])o [])as[d[Go B]];cbn [schedule]in Go;rewrite logical_select,Shape,selected,app_nil_r in Go.
 exists(d+1);split;[eapply W.link;[exact Go|apply W.one,W.firing;reflexivity]|change(d<=load w x+0)in B;lia]. Qed.
Print Assumptions file.
Print Assumptions signature.
