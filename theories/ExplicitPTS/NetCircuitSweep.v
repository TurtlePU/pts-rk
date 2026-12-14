From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetNativeRules NetNativeLocal NetPhysicalCircuit NetPortSymbols NetPortNative NetCircuitSymbols NetCircuitPortTable NetCircuitGraph NetCircuitTopology NetCircuitWires PRAMCircuitLocal RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortBox.
Import ListNotations.
Set Universe Polymorphism.
Definition stage {A:Set}(g:graph NetCircuitSymbols.symbol A)w h:=exists j,scan NetCircuitSymbols.positive NetCircuitPortTable.table g w j /\equivalent j h.
Lemma edge {A:Set}(x y:term NetCircuitSymbols.symbol A)g:encounter NetCircuitSymbols.positive NetCircuitPortTable.table x y=Some g->stage(equation x y)1 g.
Proof. intro H;exists g;split;[apply interact,H|constructor]. Qed.
Lemma still {A:Set}(x y:term NetCircuitSymbols.symbol A):encounter NetCircuitSymbols.positive NetCircuitPortTable.table x y=None->stage(equation x y)0(equation x y).
Proof. intro H;eexists;split;[apply skip,H|constructor]. Qed.
Lemma after {A:Set}(x y z:graph NetCircuitSymbols.symbol A)w:stage x w y->equivalent y z->stage x w z.
Proof. intros [g [M E]] F;exists g;split;[exact M|eapply across;eassumption]. Qed.
Lemma forked {A:Set}(g h p q:graph NetCircuitSymbols.symbol(option A))i j:stage g i p->stage h j q->stage(fresh(beside g h))(i+j)(fresh(beside p q)).
Proof. intros [x [X Q]][y [Y R]];exists(fresh(beside x y));split;[apply inside,independent;assumption|apply under_wire,components;assumption]. Qed.
Lemma coupled {A:Set}(f:nat->A)m v:equivalent(fresh(beside(equation(var None)(raise v))(machine(fun i=>Some(f i))m(var None))))(machine f m v).
Proof. eapply across;[apply forward,current_output|];rewrite(bind (fun i=>Some(f i)) (lower v)f m (var None) ltac:(intro i;reflexivity));constructor. Qed.
Lemma arrive {A:Set}(f:nat->A)x r o:equivalent(fresh(beside(equation(var None)(node JoinSecond[data(fun i=>Some(f i))x;raise o]))(machine(fun i=>Some(f i))r(var None))))(machine f(GotLeft x r)o).
Proof. replace(node JoinSecond[data(fun i=>Some(f i))x;raise o])with(raise(node JoinSecond[data f x;o]))by(change (node JoinSecond[raise(data f x);raise o]=node JoinSecond[data(fun i=>Some(f i))x;raise o]);now rewrite data_raise);cbn [machine];apply coupled. Qed.
Lemma launched {A:Set}(f:nat->A)p x o:let '(q,w):=pulse(Begin p x)in stage(machine f(Begin p x)o)w(machine f q o).
Proof. destruct p as [g|p q|p q];[destruct g| | ];apply edge,entered. Qed.
Lemma returned {A:Set}(f:nat->A)sh xs o:List.length xs<=2->let '(q,w):=pulse(External sh(Done xs))in stage(machine f(External sh(Done xs))o)w(machine f q o).
Proof. intro L;pose proof(NetCircuitGraph.received f sh xs o L)as E;cbn [pulse];destruct(pack sh xs);[apply edge|apply still];exact E. Qed.
Lemma outside {A:Set}(f:nat->A)sh t o:typed t=true->active t->let '(q,w):=pulse(External sh t)in stage(machine f(External sh t)o)w(machine f q o).
Proof. intros T L;pose proof(maximal_box Native NetCircuitSymbols.positive NetCircuitPortTable.table (fun _=>eq_refl) NetCircuitPortTable.internal f t(node(Receive sh)[o]) T L)as M;
 assert(B:native f sh t o=box Native f t(node(Receive sh)[o]))by(destruct t;try reflexivity;exfalso;eapply L;reflexivity);
 assert(E:pulse(External sh t)=let '(q,w):=NetNativeLocal.parallel t in(External sh q,w))by(destruct t;try reflexivity;exfalso;eapply L;reflexivity);
 rewrite E;destruct(NetNativeLocal.parallel t);cbn [machine];rewrite B;eapply after;[exact M|apply link_native]. Qed.
Theorem maximal m:shaped m=true->forall (A:Set)(f:nat->A)o,(returning m=false \/exists i,o=var i)->let '(q,w):=pulse m in stage(machine f m o)w(machine f q o).
Proof. induction m as [x|p x|sh t|p n IH|p q x|l L r R|x r IH];intros Sh A f o E.
 - destruct E as [No|[i ->]];[discriminate|apply still;reflexivity].
 - apply launched.
 - destruct(returns t)as [[xs ->]|Live];[apply returned;now apply Nat.leb_le|apply outside;assumption].
 - destruct(answer_or_ready n)as [[x ->]|Live];[apply edge,resumed|rewrite await by exact Live;specialize(IH Sh A f(node Then[code f p;o])(or_introl Live));destruct(pulse n);exact IH].
 - destruct x;try solve[apply still,absent;discriminate];apply edge,unpacked.
 - apply andb_true_iff in Sh as [A1 B1];specialize(R B1(option A)(fun i=>Some(f i))(var None)(or_intror(ex_intro _ None eq_refl)));
   destruct(answer_or_ready l)as [[x ->]|Live].
   + cbn [pulse];destruct(pulse r)as [z v];cbn [machine];eapply after;[eapply forked with(i:=1)(j:=v);[apply edge,left_done|exact R]|apply arrive].
   + rewrite pair_await by exact Live;specialize(L A1(option A)(fun i=>Some(f i))(node JoinFirst[var None;raise o])(or_introl Live));destruct(pulse r),(pulse l);apply forked;assumption.
 - destruct(answer_or_ready r)as [[y ->]|Live];[apply edge,NetCircuitGraph.joined|rewrite right_await by exact Live;specialize(IH Sh A f(node JoinSecond[data f x;o])(or_introl Live));destruct(pulse r);exact IH]. Qed.
Theorem actual_round {A:Set}m(f:nat->A)o:shaped m=true->(returning m=false \/exists i,o=var i)->RAMPortGraph.round NetCircuitSymbols.positive NetCircuitPortTable.table(machine f m o)(snd(pulse m))(machine f(fst(pulse m))o).
Proof. intros H X;pose proof(maximal m H A f o X)as M;destruct(pulse m)as [q w];destruct M as [g [T E]];eapply sweep;[constructor|apply NetCircuitTopology.visible|exact T|exact E]. Qed.
Theorem evaluates {A:Set}m d v x(f:nat->A)o:NetCircuit.runs m d v x->shaped m=true->RAMPortTrace.path NetCircuitSymbols.positive NetCircuitPortTable.table(machine f m o)d v(machine f(Return x)o).
Proof. induction 1 as [out|m s d u w x Live Tick Trail IH];intro Sh;[constructor|]. assert(L: returning m=false)by(destruct m;try reflexivity;exfalso;eapply Live;reflexivity);pose proof(actual_round m f o Sh (or_introl L))as R;pose proof(NetPhysicalCircuit.exact m Sh)as E;pose proof(installed m Sh)as P;rewrite E,Tick in R,P;econstructor;[exact R|exact(IH P)]. Qed.
