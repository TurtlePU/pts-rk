From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetNativeRules NetNativeLocal NetPortSymbols RAMPortGraph RAMPortAlgebra NetPortNative NetPortDrawing NetPortActions RAMPortExposure.
Import ListNotations.
Set Universe Polymorphism.
Definition frontier_step {A:Set}(g:graph symbol A)w h:=exists j,scan NetPortNative.positive NetPortNative.table g w j /\equivalent j h.
Lemma edge {A:Set}(x y:term symbol A)g:encounter positive table x y=Some g->frontier_step(equation x y)1 g.
Proof. intro E;exists g;split;[now apply interact|constructor]. Qed.
Lemma still {A:Set}(x y:term symbol A):encounter positive table x y=None->frontier_step(equation x y)0(equation x y).
Proof. intro E;eexists;split;[now apply skip|constructor]. Qed.
Lemma after {A:Set}(x y z:graph symbol A)w:frontier_step x w y->equivalent y z->frontier_step x w z.
Proof. intros [g [M E]] F;exists g;split;[exact M|eapply across;eassumption]. Qed.
Lemma forks {A:Set}(x y p q:graph symbol(option A))i j:frontier_step x i p->frontier_step y j q->frontier_step(fresh(beside x y))(i+j)(fresh(beside p q)).
Proof. intros [g [L E]][h [R F]];exists(fresh(beside g h));split;[apply inside,independent;assumption|apply under_wire,components;assumption]. Qed.
Definition neutral {A:Set}(f:nat->term symbol A):=forall i,exists x,f i=var x.
Lemma lift_neutral {A:Set}(f:nat->term symbol A):neutral f->neutral(fun i=>raise(f i)).
Proof. intros H i;destruct(H i)as [x ->];exists(Some x);reflexivity. Qed.
Lemma drawn_job {A:Set}(f:nat->term symbol A)c t xs o:neutral f->length xs=registers c->
 let '(u,w):=tick(NetControl.Job c t xs)in frontier_step(drawing f(NetControl.Job c t xs)o)w(drawing f u o).
Proof. intros F X;cbn [tick];destruct(inspect t)as [[h ch]|]eqn:H.
 - pose proof(job_pair f _ _ _ o _ _ H X)as E;destruct(invoke c t xs);[apply edge|apply still];exact E.
 - destruct t;try discriminate;match goal with H:inspect(Wire ?i)=None|-_=>destruct(F i)as [j Z] end;assert(K:invoke c(Wire i)xs=None)by(destruct c;reflexivity);rewrite K;cbn [interaction drawing cell];rewrite Z;apply still;reflexivity.
Qed.
Lemma drawn_post {A:Set}(f:nat->term symbol A)k xs o:length xs<=2->let '(u,w):=tick(Wait k(Done xs))in
 frontier_step(drawing f(Wait k(Done xs))o)w(drawing f u o).
Proof. intro N;pose proof(post_pair f k xs o N)as E;cbn [tick];destruct(unary_return k xs);[apply edge|apply still];exact E. Qed.
Lemma drawn_right {A:Set}(f:nat->term symbol A)k xs ys o:length xs<=2->length ys<=2->let '(u,w):=tick(Waiting k xs(Done ys))in
 frontier_step(drawing f(Waiting k xs(Done ys))o)w(drawing f u o).
Proof. intros N M;pose proof(right_pair f k xs ys o N M)as E;cbn [tick];destruct(NetExchange.finish2 k xs ys);[apply edge|apply still];exact E. Qed.
Lemma coupled {A:Set}(f:nat->term symbol A)t v:equivalent
 (fresh(beside(equation(var None)(raise v))(drawing(fun i=>raise(f i))t(var None))))(drawing f t v).
Proof. eapply across;[apply forward,fresh_output|];rewrite sub_draw;cbn [sub_term lower];replace(drawing(fun i=>sub_term(lower v)(raise(f i)))t v)with(drawing f t v)by(apply draw_ext;intro;symmetry;apply lowered);constructor. Qed.
Lemma arrived {A:Set}(f:nat->term symbol A)k xs o t:
 equivalent(fresh(beside(equation(var None)(node(JoinRight k(count_of(length xs)))(map(cell(fun i=>raise(f i)))xs++[raise o])))(drawing(fun i=>raise(f i))t(var None))))
 (drawing f(Waiting k xs t)o).
Proof. cbn [drawing];set(v:=node(JoinRight k(count_of(length xs)))(map(cell f)xs++[o]));assert(E:raise v=node(JoinRight k(count_of(length xs)))(map(cell(fun i=>raise(f i)))xs++[raise o])).
 { unfold v,raise;cbn [sub_term];rewrite map_app,NetPortDrawing.map_sub;reflexivity. } rewrite <-E;apply coupled. Qed.
Lemma wait_tick k t:active t->tick(Wait k t)=let '(u,v):=tick t in(Wait k u,v).
Proof. destruct t;intro Alive;try reflexivity;exfalso;eapply Alive;reflexivity. Qed.
Lemma right_tick k xs t:active t->tick(Waiting k xs t)=let '(u,v):=tick t in(Waiting k xs u,v).
Proof. destruct t;intro Alive;try reflexivity;exfalso;eapply Alive;reflexivity. Qed.
Lemma pair_tick k l r:active l->tick(Join k l r)=let '(b,v):=tick r in let '(a,w):=tick l in(Join k a b,w+v).
Proof. destruct l;intro Alive;try reflexivity;exfalso;eapply Alive;reflexivity. Qed.
Theorem maximal t:typed t=true->forall (A:Set)(f:nat->term symbol A)o,neutral f->(active t \/exists j,o=var j)->
 let '(u,w):=tick t in frontier_step(drawing f t o)w(drawing f u o).
Proof.
 induction t as [xs|c t xs|k l IH|k l L r R|k xs r IH];intros H A f o N O.
 - destruct O as [Bad|[j ->]];[exfalso;eapply Bad;reflexivity|apply still;reflexivity].
 - apply drawn_job;[exact N|apply Nat.eqb_eq,H].
 - cbn [typed] in H;destruct(returns l)as [[xs ->]|Live];[apply drawn_post,Nat.leb_le,H|].
   rewrite wait_tick by exact Live;specialize(IH H A f(node(Post(label k))(map(cell f)(post_slots k)++[o]))N(or_introl Live));destruct(tick l);exact IH.
 - cbn [typed] in H;apply andb_true_iff in H as [T U];pose proof(lift_neutral f N)as F;
   specialize(R U (option A)(fun i=>raise(f i))(var None)F (or_intror(ex_intro _ None eq_refl)));
   destruct(returns l)as [[xs ->]|Live].
   + cbn [tick];destruct(tick r)as [s v]eqn:D;cbn [drawing];eapply after;[eapply forks with(i:=1)(j:=v);[apply edge,left_pair;apply Nat.leb_le,T|exact R]|apply arrived].
   + rewrite pair_tick by exact Live;specialize(L T (option A)(fun i=>raise(f i))(node(JoinLeft k)[var None;raise o])F (or_introl Live));
     destruct(tick r),(tick l);apply forks;assumption.
 - cbn [typed] in H;apply andb_true_iff in H as [C T];apply Nat.leb_le in C;destruct(returns r)as [[ys ->]|Live];[apply drawn_right;[exact C|apply Nat.leb_le,T]|].
   rewrite right_tick by exact Live;specialize(IH T A f(node(JoinRight k(count_of(length xs)))(map(cell f)xs++[o]))N(or_introl Live));destruct(tick r);exact IH.
Qed.
Theorem with_output t A(f:nat->term symbol A)o:typed t=true->neutral f->(active t \/exists j,o=var j)->
 round positive table(drawing f t o)(snd(parallel t))(drawing f(fst(parallel t))o).
Proof. intros T N P;rewrite functional by exact T;pose proof(maximal t T A f o N P)as M;destruct(tick t)as [u w];destruct M as [g [Q E]];
 eapply sweep;[apply same|apply RAMPortExposure.visible|exact Q|exact E]. Qed.
Theorem native_round t A(f:nat->term symbol A)o:typed t=true->active t->neutral f->
 round positive table(drawing f t o)(snd(parallel t))(drawing f(fst(parallel t))o).
Proof. intros H X N;apply with_output;auto. Qed.
