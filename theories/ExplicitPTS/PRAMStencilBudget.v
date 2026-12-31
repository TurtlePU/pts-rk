From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetBatch PRAMStencil PRAMSourceTape PRAMGeneratorMachine PRAMScriptCost PRAMScriptAssembly PRAMStencilScript PRAMWireGrade.
Import ListNotations.
Fixpoint copies s:=match s with constant _|input _=>20|plus x y|minus x y|times x y=>3+copies x+copies y
 |succ x|halve x|root x|depth x|power x=>copies x end.
Lemma wire_fee op s f w:arith_cost op s f w<=arith_cost op s f []+copies s*agents(environment f w).
Proof. induction s;cbn [arith_cost copies];nia. Qed.
Definition small_word op s f k:=agents(num f s)<=k /\ arith_cost op s f []<=k.
Definition small_clock op s f k:=small_word op s f k /\ agents(port_node(read f s))<=k /\
 price op (num f s) (port_node(read f s))<=k /\ read f s<=k.
Definition indices op count k:=forall j,j<=count->agents(nat_word j)<=k /\ price op (nat_word j) (nat_word(S j))<=k.
Fixpoint funded op q f k:Prop:=match q with
 |fixed _|slot _=>True|word s=>small_word op s f k|unary s=>small_clock op s f k
 |pair a b|join a b=>funded op a f k /\ funded op b f k
 |zero_case s a b=>small_word op s f k /\ funded op a f k /\ funded op b f k
 |loop s i b=>small_clock op s f k /\ indices op (read f s) k /\ funded op i f k /\ forall j,j<read f s->funded op b (j::f) k end.
Lemma funded_numeric op q:forall f k,funded op q f k->numeric q f k.
Proof. induction q;intros f k F;cbn [numeric];cbn [funded] in F;unfold small_clock,small_word,num in F;intuition eauto. Qed.
Lemma output_copy q:concrete q=true->forall f w,Forall copyable w->copyable(build q f w).
Proof. induction q;intros C f w W;cbn [build];cbn [concrete] in C.
 - apply tree_ok_iff,C.
 - apply number_copy.
 - apply port_copy.
 - apply nth_copy,W.
 - apply andb_true_iff in C;constructor;intuition.
 - apply andb_true_iff in C;assert(A:copyable(build q1 f w))by intuition;assert(B:copyable(build q2 f w))by intuition.
   induction A;cbn [concat];auto using copyable.
 - apply andb_true_iff in C as [I B]. induction(read f count) as [|j IH];[auto|cbn;apply IHq2;[exact B|constructor;assumption]].
 - apply andb_true_iff in C;destruct (_=?0);intuition.
Qed.
Lemma prefix_below k w:prefix_mass k w<=agents(chain w).
Proof. revert w;induction k;intros [|x w];cbn [prefix_mass chain agents];try lia;specialize(IHk w);lia. Qed.
Lemma part_input q f w:prefix_mass (arity q) w<=agents(environment f w).
Proof. pose proof(prefix_below (arity q) w);cbn [environment agents];lia. Qed.
Definition space q k m:=material q k+uses q*m.
Lemma resident q f w k m:linear q=true->numeric q f k->agents(environment f w)<=m->
 agents(build q f w)<=space q k m.
Proof. intros L N M;pose proof(bounded_output q L f w k N);pose proof(part_input q f w);unfold space;nia. Qed.
Lemma partial_space c i b f w k m j:linear (loop c i b)=true->numeric (loop c i b) f k->agents(environment f w)<=m->j<=read f c->
 agents(accumulate b f w (build i f w) j)<=space (loop c i b) k m.
Proof. intros L N M J;apply (resident (loop (constant j) i b) f w k m);cbn [numeric read] in *;intuition;try lia.
 assert(B:forall l,l<read f c->numeric b (l::f) k)by tauto;apply B;lia.
Qed.
Definition row_size c i b k m:=10+k+m+space (loop c i b) k m.
(** One formula bounds both transitions and total active pairs. Its parameters
    are a scalar budget and the size of the incoming wire environment. *)
Fixpoint effort q k m:=match q with
 |fixed _|slot _=>20*(1+m)
 |word s=>k+copies s*m
 |unary s=>2+2*k+copies s*m
 |pair a b=>10+3*m+effort a k m+effort b k m
 |join a b=>15+3*m+effort a k m+effort b k m+10*space a k m
 |zero_case s a b=>30+3*m+6*k+copies s*m+effort a k m+effort b k m
 |loop c i b=>let r:=row_size c i b k m in
    150*(1+r)+5*k+copies c*m+effort i k m+k*(305*(1+r)+k+effort b k r) end.
