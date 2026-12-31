From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion NetPortDiscipline.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** A trail is a maximal parallel path with its interface protected until
    the last round. Two trails can thus share a wire even when their
    execution times differ. No rule can fire across it prematurely. *)
Section Traces.
Context {S:Set}(p:S->bool)(T:S->S->option(graph@{Set Set Set Set} S nat)).
Inductive closed_round {A:Set}(g:graph S A)w(h:graph S A):Prop:=
| invisible u v:equivalent g u->exposed u->root_wires u=[]->scan p T u w v->equivalent v h->closed_round g w h.
Inductive trail {A:Set}:graph S A->nat->nat->graph S A->Prop:=
| stop g:trail g 0 0 g
| step_closed g h z w d v:closed_round g w h->trail h d v z->trail g (Datatypes.S d)(w+v)z.
Lemma actual {A:Set}(g z:graph S A)d w:trail g d w z->RAMPortTrace.path p T g d w z.
Proof. induction 1;[constructor|econstructor;[destruct H;econstructor;eassumption|assumption]]. Qed.
Lemma firing {A:Set} {x y:term S A} g:encounter p T x y=Some g->
 closed_round (equation x y) 1 g.
Proof. destruct x,y;try discriminate;intro E;eapply invisible;
 [constructor|exact I|reflexivity|apply interact,E|constructor]. Qed.
Lemma one {A:Set}(g h:graph S A)w:closed_round g w h->trail g 1 w h.
Proof. intro E;rewrite <-(Nat.add_0_r w);eapply step_closed;[exact E|constructor]. Qed.
Lemma one_closed {A:Set} x xs y ys g:encounter p T(node x xs)(node y ys)=Some g->@trail A(equation(node x xs)(node y ys))1 1 g.
Proof. intro E;apply step_closed with(w:=1)(v:=0)(h:=g);[eapply invisible;[constructor|exact I|reflexivity|apply interact,E|constructor]|constructor]. Qed.
Lemma after {A:Set}(g h z:graph S A)d w:trail g d w h->0<d->equivalent h z->trail g d w z.
Proof. induction 1;[lia|];intros _ Eq;destruct d;[inversion H0;subst;apply step_closed with(h:=z);[inversion H;subst;eapply invisible;eauto using across|constructor]|eapply step_closed;[exact H|apply IHtrail;[lia|exact Eq]]]. Qed.
Lemma append {A:Set}(g h:graph S A)d w:trail g d w h->forall z e u,trail h e u z->trail g(d+e)(w+u)z.
Proof. induction 1;intros;cbn[Nat.add];[assumption|rewrite <-Nat.add_assoc;eapply step_closed;eauto]. Qed.
(** Only the side that arrives first can expose the shared name.
    At that point it is a single blocked equation, with zero work. *)
Definition waiting {A:Set} (g:graph S(option A)) :=
 exposed g /\ root_wires g=[None] /\ scan p T g 0 g.

Lemma paired {A:Set} (l r a b:graph S(option A)) i j :
 (closed_round l i a \/ (waiting l /\ i=0 /\ l=a)) ->
 (closed_round r j b \/ (waiting r /\ j=0 /\ r=b)) ->
 (closed_round l i a \/ closed_round r j b) ->
 closed_round (fresh(beside l r)) (i+j) (fresh(beside a b)).
Proof.
 intros L R H.
 assert (part: forall (x y:graph S(option A)) k,
   (closed_round x k y \/ (waiting x /\ k=0 /\ x=y)) ->
   exists u v, equivalent x u /\ exposed u /\
   (root_wires u=[] \/ root_wires u=[None]) /\ scan p T u k v /\ equivalent v y).
 { intros x y k [[u v E V Z M F]|[[V [Z M]] [-> <-]]].
   - exists u,v;auto 8.
   - exists x,x;auto 8 using same. }
 destruct H as [[u v E V Z M F]|[u v E V Z M F]].
 - destruct(part _ _ _ R)as[x[y[B[C[D[N G]]]]]].
   eapply invisible with(u:=fresh(beside u x))(v:=fresh(beside v y));
     [apply under_wire,components;assumption| | |apply inside,independent;assumption|apply under_wire,components;assumption];
     cbn [exposed root_wires];destruct D as[D|D];rewrite Z,D;cbn;auto.
 - destruct(part _ _ _ L)as[x[y[B[C[D[N G]]]]]].
   eapply invisible with(u:=fresh(beside x u))(v:=fresh(beside y v));
     [apply under_wire,components;assumption| | |apply inside,independent;assumption|apply under_wire,components;assumption];
     cbn [exposed root_wires];destruct D as[D|D];rewrite Z,D;cbn;auto.
Qed.

Theorem join_waiting {A:Set} (l a r b:graph S(option A)) dl wl dr wr :
 trail l dl wl a -> trail r dr wr b -> waiting a -> waiting b ->
 trail (fresh(beside l r)) (Nat.max dl dr) (wl+wr) (fresh(beside a b)).
Proof.
 intro L;revert r dr wr.
 induction L as [a|l h a i dl wl Q L IH].
 - intros r dr wr R;induction R as [r|r h b j dr wr Qr R IH];intros A0 B0.
   + constructor.
   + cbn [Nat.max Nat.add];eapply step_closed with(w:=0+j)(h:=fresh(beside a h));
     [apply paired;auto|apply IH;assumption].
 - intros r dr wr R A0 B0;inversion R as [|r' k b' j d w Qr Tail];subst.
   + rewrite Nat.max_0_r;replace(i+wl+0)with((i+0)+(wl+0))by lia.
     eapply step_closed with(h:=fresh(beside h b))(w:=i+0);[apply paired;auto|rewrite <-(Nat.max_0_r dl);apply IH;[constructor|assumption|assumption]].
   + cbn [Nat.max].
     replace(i+wl+(j+w))with((i+j)+(wl+w))by lia.
     eapply step_closed with(h:=fresh(beside h k))(w:=i+j);[apply paired;auto|apply IH;assumption].
Qed.
End Traces.
