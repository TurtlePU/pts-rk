From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion NetPortDiscipline.
From PTSrk.ExplicitPTS.research Require RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma term_roots {S A:Set}(t:term S A):exists xs,names t=root_names t++xs.
Proof. destruct t;[exists[]|eexists];reflexivity. Qed.
Lemma shuffle {X}(l r a b:list X):Permutation((l++a)++(r++b))((l++r)++(a++b)).
Proof. rewrite <-!app_assoc;apply Permutation_app_head;rewrite !app_assoc;apply Permutation_app_tail,Permutation_app_comm. Qed.
Lemma root_slots {S A:Set}(g:graph S A):exists xs,Permutation(free_names g)(root_wires g++xs).
Proof. induction g as[A|A x1 x2|A g1 IHg1 g2 IHg2|A g IHg].
 - exists[];constructor.
 - destruct(term_roots x1)as[x X],(term_roots x2)as[y Y];exists(x++y);cbn[free_names root_wires];rewrite X,Y;apply shuffle.
 - destruct IHg1 as[x X],IHg2 as[y Y];exists(x++y);cbn [free_names root_wires];eapply Permutation_trans;[apply Permutation_app;[exact X|exact Y]|apply shuffle].
 - destruct IHg as[x X];exists(unbind x);cbn[free_names root_wires];rewrite <-unbind_app;apply flat_preserved,X. Qed.
Lemma single_root {S A:Set}(g:graph S(option A)):free_names g=[None]->root_wires g=[] \/ root_wires g=[None].
Proof. intro F;destruct(root_slots g)as[x X];rewrite F in X;pose proof(Permutation_length X)as N;rewrite length_app in N;cbn [length]in N;destruct(root_wires g)as[|a[|b tl]];[auto| |cbn in N;lia].
 assert(In a[None])by(apply(Permutation_in _ (Permutation_sym X));now left);destruct H as[<-|[]];auto. Qed.
Section Traces.
Context {S:Set}(p:S->bool)(T:S->S->option(graph@{Set Set Set Set} S nat)).
Inductive closed_round {A:Set}(g:graph S A)w(h:graph S A):Prop:=
| invisible u v:equivalent g u->exposed u->root_wires u=[]->scan p T u w v->equivalent v h->closed_round g w h.
Inductive trail {A:Set}:graph S A->nat->nat->graph S A->Prop:=
| stop g:trail g 0 0 g
| step_closed g h z w d v:closed_round g w h->trail h d v z->trail g (Datatypes.S d)(w+v)z.
Lemma actual {A:Set}(g z:graph S A)d w:trail g d w z->RAMPortTrace.path p T g d w z.
Proof. induction 1;[constructor|econstructor;[destruct H;econstructor;eassumption|assumption]]. Qed.
Lemma together {A:Set}(l a r b:graph S(option A))i j:free_names l=[None]->round p T l i a->closed_round r j b->
 closed_round(fresh(beside l r))(i+j)(fresh(beside a b)).
Proof. intros F Q [u' v' L' E' Closed Scan' H'];inversion Q as[g u v h w L E Scan H];subst.
 assert(Fr:free_names u=[None])by(apply Permutation_length_1_inv;rewrite <-F;apply same_boundary,L).
 destruct(single_root u Fr)as[Roots|Roots];
 eapply invisible with(u:=fresh(beside u u'))(v:=fresh(beside v v'));[apply under_wire,components;assumption| | |apply inside,independent;assumption|apply under_wire,components;assumption|
 apply under_wire,components;assumption| | |apply inside,independent;assumption|apply under_wire,components;assumption];
 cbn[exposed root_wires];rewrite Roots,Closed;cbn;auto. Qed.
Lemma one_closed {A:Set} x xs y ys g:encounter p T(node x xs)(node y ys)=Some g->@trail A(equation(node x xs)(node y ys))1 1 g.
Proof. intro E;apply step_closed with(w:=1)(v:=0)(h:=g);[eapply invisible;[constructor|exact I|reflexivity|apply interact,E|constructor]|constructor]. Qed.
Lemma after {A:Set}(g h z:graph S A)d w:trail g d w h->0<d->equivalent h z->trail g d w z.
Proof. induction 1;[lia|];intros _ Eq;destruct d;[inversion H0;subst;apply step_closed with(h:=z);[inversion H;subst;eapply invisible;eauto using across|constructor]|eapply step_closed;[exact H|apply IHtrail;[lia|exact Eq]]]. Qed.
Lemma append {A:Set}(g h:graph S A)d w:trail g d w h->forall z e u,trail h e u z->trail g(d+e)(w+u)z.
Proof. induction 1;intros;cbn[Nat.add];[assumption|rewrite <-Nat.add_assoc;eapply step_closed;eauto]. Qed.
Lemma unary {A:Set}(g z:graph S A)n:RadixScatterNextLinearTrace.line p T g n z->trail g n n z.
Proof. induction 1;[constructor|destruct x,y;try discriminate;apply step_closed with(w:=1)(v:=n)(h:=g);
 [eapply invisible;[constructor|exact I|reflexivity|apply interact,H|constructor]|assumption]]. Qed.
Context(ar:S->nat)(bound:nat)(sig:rules_well_formed p ar T bound).
Lemma cover {A:Set}(right dest:graph S(option A))d work:trail right d work dest->forall(left:graph S(option A)) dl wl value,
 RAMPortTrace.path p T left dl wl(equation value(var None))->legal ar left->free_names left=[None]->dl<=d->
 trail(fresh(beside left right))d(wl+work)(fresh(beside(equation value(var None))dest)).
Proof. induction 1 as[r|r h z w d e R Rest IH];intros l dl wl val L Legal F Less.
 - assert(dl=0)by lia;subst;inversion L;subst;constructor.
 - inversion L as[|a b v n w' b0 Q Qs];subst.
   + assert(Q:round p T(equation val(var None))0(equation val(var None))).
     { eapply sweep;[constructor|exact I|apply skip;destruct val;reflexivity|constructor]. }
     change(trail(fresh(beside(equation val(var None))r))(Datatypes.S d)((0+w)+(0+e))(fresh(beside(equation val(var None))z)));
     eapply step_closed;[apply together;[exact F|exact Q|exact R]|apply IH with(dl:=0);[constructor|exact Legal|exact F|lia]].
   + destruct(@reduction S p ar T bound sig _ _ _ _ Q Legal)as[Edge Legal'];assert(F':free_names b=[None])by(apply Permutation_length_1_inv;rewrite <-F;apply Permutation_sym,Edge).
     replace(v+w'+(w+e))with((v+w)+(w'+e))by lia;eapply step_closed;[apply together;[exact F|exact Q|exact R]|apply IH with(dl:=n);[exact Qs|exact Legal'|exact F'|lia]]. Qed.
End Traces.
Print Assumptions cover.
