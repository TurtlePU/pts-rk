From PTSrk.ExplicitPTS.research Require RadixScatterNextParallel.
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixScatterNextOpen.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Trace.
Context {S A:Set}(p:S->bool)(t:S->S->option(graph@{Set Set Set Set} S nat)).
Inductive line:graph S A->nat->graph S A->Prop:=
| done g:line g 0 g
| fire x y g n dst:encounter p t x y=Some g->line g n dst->line(equation x y)(Datatypes.S n)dst.
Lemma trace g n dst:line g n dst->RAMPortTrace.path p t g n n dst.
Proof. induction 1;[constructor|eapply step with(v:=1);[apply firing;eassumption|assumption]]. Qed.
Lemma join g n u:line g n u->forall m z,line u m z->line g(n+m)z.
Proof. induction 1;intros;cbn[Nat.add];[assumption|eapply fire;eauto]. Qed.
Lemma once x y z:encounter p t x y=Some z->line(equation x y)1 z.
Proof. intro;apply fire with(g:=z);[assumption|constructor]. Qed.
Lemma unary (g z:graph S A)n:line g n z->RadixScatterNextParallel.trail p t g n n z.
Proof. induction 1;[constructor|destruct x,y;try discriminate;apply RadixScatterNextParallel.step_closed with(w:=1)(v:=n)(h:=g);
 [eapply RadixScatterNextParallel.invisible;[constructor|exact I|reflexivity|apply interact,H|constructor]|assumption]]. Qed.
End Trace.
Theorem install {S T A B:Set}(i:S->T)(ps:S->bool)(pt:T->bool)
(st:S->S->option(graph@{Set Set Set Set} S nat))(tt:T->T->option(graph@{Set Set Set Set} T nat))
(polar:forall s,pt(i s)=ps s)
(active:forall p n g,st p n=Some g ->tt(i p)(i n)=Some(place i g))
(f:A->term T B)g n z:line ps st g n z->line pt tt(graft i f g)n(graft i f z).
Proof. induction 1;[constructor|unfold graft in *;cbn [place sub_graph];eapply fire;[|exact IHline];eapply RadixScatterNextOpen.graft_hit;eassumption]. Qed.
Print Assumptions install.
