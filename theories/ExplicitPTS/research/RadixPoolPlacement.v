From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec CompactRecords CompactMachine ClosedTarget RAMInput RecordRequests RAMPlacement RAMFileLayout.
From PTSrk.ExplicitPTS.research Require Import RadixPoolSites.
From PTSrk.ExplicitPTS.research Require RadixOperandForest RadixArgumentSites.
Import ListNotations.
Set Implicit Arguments.
Module L:=RadixArgumentLayout. Module P:=RadixOperandForest.
Definition keys:=map (@snd bool nat).
Definition window i n xs:=NoDup(keys xs) /\forall p,In p(keys xs)->i<=p<i+n.
Lemma none i n:window i n []. Proof. split;[constructor|cbn;tauto]. Qed.
Lemma join i n j m k h xs ys:window i n xs->window j m ys->i+n<=j->k<=i->j+m<=k+h->window k h(xs++ys).
Proof. intros[N X][M Y]Gap LB UB;unfold window,keys;rewrite map_app;split;[apply NoDup_app;auto;intros p a b;specialize(X p a);specialize(Y p b);lia|
 intros p In0;apply in_app_or in In0 as[A|B];[specialize(X p A)|specialize(Y p B)];lia]. Qed.
Lemma widen i n j m xs:window i n xs->j<=i->i+n<=j+m->window j m xs.
Proof. intros[N B]L U;split;auto;intros p P0;specialize(B p P0);lia. Qed.
Lemma put i n j m b k xs:window j m xs->i<=k<j->j+m<=i+n->window i n((b,k)::xs).
Proof. intros[N B]K U;unfold window,keys;cbn [map snd];split;[constructor;auto;intro T;specialize(B k T);lia|intros p [<-|T];[lia|specialize(B p T);lia]]. Qed.
Lemma swapped i n j m k h xs ys:window i n xs->window j m ys->j+m<=i->k<=j->i+n<=k+h->window k h(xs++ys).
Proof. intros[N X][M Y]Gap LB UB;unfold window,keys;rewrite map_app;split;[apply NoDup_app;auto;intros p A B;specialize(X p A);specialize(Y p B);lia|
 intros p In0;apply in_app_or in In0 as[A|B];[specialize(X p A)|specialize(Y p B)];lia]. Qed.
Lemma raw_nonempty t:0<L.raw_size t. Proof. apply nonempty_size. Qed.
Lemma inline_ok c:forall p,window p(L.proof_size c)(inline_at c p).
Proof. induction c;intro p;cbn [inline_at];try apply none.
 all:try solve[eapply widen;[apply IHc|lia|unfold L.proof_size;cbn [proof_node nodes];lia]].
 all:try solve[eapply join;[apply IHc1|apply IHc2| | |];unfold L.proof_right,L.proof_left,L.proof_size,L.raw_size;cbn [proof_node nodes];lia].
 eapply put with(j:=L.proof_left p(application_code A B c1 c2))(m:=L.proof_size c1+L.proof_size c2).
 - eapply join;[apply IHc1|apply IHc2| | |];unfold L.proof_right,L.proof_left,L.proof_size,L.raw_size;lia.
 - pose proof(raw_nonempty B);unfold L.proof_left;lia.
 - unfold L.proof_left,L.proof_size,L.raw_size;cbn [proof_node nodes];lia.
Qed.
Lemma declared_ok t:forall p,window p(L.raw_size t)(declared_at t p).
Proof. destruct t as[r|g|i|[| |]a b];intros;try apply none.
 cbn[declared_at];pose proof(raw_nonempty a);pose proof(raw_nonempty b);unfold window,keys;cbn [map snd];split.
 - repeat constructor;cbn;intuition lia.
 - intros k [<-|[<-|[]]];unfold L.raw_size in *;cbn[raw_node nodes];lia.
Qed.
Theorem file_ok lib:forall p,window p(L.lib_size lib)(file_at lib p).
Proof. induction lib as[|prev IH term ty];intro p;[apply none|];cbn [file_at];set(i:=S p+L.lib_size prev).
 eapply swapped with(j:=S p)(m:=L.lib_size prev+L.proof_size term).
 - apply declared_ok.
 - eapply swapped;[apply inline_ok|apply IH| | |];unfold i;lia.
 - unfold i;lia.
 - lia.
 - unfold i,L.lib_size,L.proof_size,L.raw_size;cbn[library_node nodes];lia.
Qed.
Definition located xs (z:site) (a:P.rawpick):=fst z=fst a /\placed xs(snd z)(raw_node(snd a)).
Lemma child1 xs p c i x:placed xs p c->nth_error(children_of c)i=Some x->placed xs(position p c i)x.
Proof. intros At Child;rewrite <-(physical_child xs p c i At);[apply(@located_child xs p c i x At Child)|apply nth_error_Some;congruence]. Qed.
Lemma local_sites xs c:forall p,placed xs p(proof_node c)->Forall2(located xs)(inline_at c p)(P.inline c).
Proof. induction c;intros p H;cbn[inline_at P.inline];try constructor.
 all:try match goal with |-Forall2 _ (_++_) (_++_)=>apply Forall2_app end.
 all:try solve[apply IHc1 || apply IHc2 || apply IHc;first[exact(@child1 xs p _ 0 _ H eq_refl)|exact(@child1 xs p _ 1 _ H eq_refl)|
 exact(@child1 xs p _ 2 _ H eq_refl)|exact(@child1 xs p _ 3 _ H eq_refl)]].
 all:try solve[unfold located;split;[reflexivity|exact(@child1 xs p _ 1 _ H eq_refl)]].
Qed.
Lemma statement_sites xs t:forall p,placed xs p(raw_node t)->Forall2(located xs)(declared_at t p)(P.decl t).
Proof. destruct t as[r|k|i|[| |]a b];intros p H;cbn [declared_at P.decl];repeat constructor;
 first[exact(@child1 xs p _ 0 _ H eq_refl)|exact(@child1 xs p _ 1 _ H eq_refl)]. Qed.
Theorem file_sites xs lib:forall p,placed xs p(library_node lib)->Forall2(located xs)(file_at lib p)(P.file lib).
Proof. induction lib;intros p H;cbn [file_at P.file];[constructor|];apply Forall2_app;[apply statement_sites;exact(@child1 xs p _ 2 _ H eq_refl)|];apply Forall2_app;
 [apply local_sites;exact(@child1 xs p _ 1 _ H eq_refl)|apply IHlib;exact(@child1 xs p _ 0 _ H eq_refl)]. Qed.
Print Assumptions file_sites.
Print Assumptions file_ok.
