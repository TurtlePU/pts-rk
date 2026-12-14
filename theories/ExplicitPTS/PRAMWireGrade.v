From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetBatch PRAMStencil PRAMSourceTape.
Import ListNotations.
(** Slot zero is the accumulator of the current loop. Each iteration may
    retain it once. The seed can use the enclosing environment. *)
Fixpoint uses q:=match q with slot _=>1|pair a b|join a b=>uses a+uses b
 |loop _ s _=>uses s|zero_case _ a b=>Nat.max (uses a) (uses b)|_=>0 end.
Fixpoint arity q:=match q with slot i=>S i|pair a b|join a b|zero_case _ a b=>Nat.max (arity a) (arity b)
 |loop _ s _=>arity s|_=>0 end.
Fixpoint linear q:=match q with
 |pair a b|join a b|zero_case _ a b=>linear a&&linear b
 |loop _ s b=>linear s&&linear b&&(uses b<=?1)&&(arity b<=?1)|_=>true end.
Fixpoint tree_ok t:=match t with Nil|Blank=>true|NetWords.Bit _ x|Leaf x=>tree_ok x
 |Cell x y|Fork x y=>tree_ok x&&tree_ok y|_=>false end.
Lemma tree_ok_iff x:tree_ok x=true<->copyable x.
Proof. split;[induction x;cbn;try discriminate;intro C;try apply andb_true_iff in C;constructor;tauto|induction 1;cbn;try reflexivity;try assumption;now rewrite IHcopyable1,IHcopyable2]. Qed.
Fixpoint concrete q:=match q with fixed t=>tree_ok t|pair a b|join a b|loop _ a b|zero_case _ a b=>concrete a&&concrete b|_=>true end.
Definition largest xs:=fold_right Nat.max 0 xs.
Fixpoint prefix_mass k (w:list tree):=match k,w with S j,t::ts=>Nat.max (agents t) (prefix_mass j ts)|_,_=>1 end.
Lemma prefix_pos k w:1<=prefix_mass k w.
Proof. revert w;induction k;intros [|x w];cbn;try lia;specialize(IHk w);lia. Qed.
Lemma prefix_mono k j w:k<=j->prefix_mass k w<=prefix_mass j w.
Proof. revert j w;induction k;intros j w L.
 - apply prefix_pos.
 - destruct j;[lia|];destruct w as [|x w];cbn;[lia|apply Nat.max_le_compat_l,IHk;lia].
Qed.
Lemma project_mass i w:agents(nth i w Nil)<=prefix_mass (S i) w.
Proof. revert w;induction i;intros [|t w].
 - reflexivity.
 - apply Nat.le_max_l.
 - reflexivity.
 - eapply Nat.le_trans;[apply IHi|apply Nat.le_max_r]. Qed.
Lemma concat_mass x y:agents (concat x y)<=agents x+agents y.
Proof. induction x;cbn;lia. Qed.
(** A scalar bound counts every binary word, unary result and loop count
    reached during construction. It does not depend on incoming trees. *)
Fixpoint numeric (q:stencil) (f:list nat) (k:nat):Prop:=match q with
 |fixed _|slot _=>True|word s=>agents(nat_word (read f s))<=k|unary s=>agents(port_node(read f s))<=k
 |pair a b|join a b=>numeric a f k /\ numeric b f k|zero_case _ a b=>numeric a f k /\ numeric b f k
 |loop c s b=>read f c<=k /\ numeric s f k /\ forall j,j<read f c->numeric b (j::f) k end.
Fixpoint material q k:=match q with fixed t=>agents t|slot _=>0|word _|unary _=>k
 |pair a b|join a b=>1+material a k+material b k|zero_case _ a b=>material a k+material b k
 |loop _ a b=>material a k+k*(1+material b k) end.
Definition accumulate (body:stencil) (f:list nat) (w:list tree) (seed:tree):nat->tree:=
 fix go j:=match j with 0=>seed|S i=>build body (i::f) (go i::w) end.
Lemma loop_eq c s b f w:build (loop c s b) f w=accumulate b f w (build s f w) (read f c).
Proof. reflexivity. Qed.
Theorem bounded_output q:linear q=true->forall f w k,numeric q f k->
 agents(build q f w)<=material q k+uses q*prefix_mass (arity q) w.
Proof.
 induction q;intros L f w k N;cbn [linear] in L;cbn [numeric] in N;cbn [build material arity uses].
 - lia.
 - lia.
 - lia.
 - pose proof(project_mass i w);lia.
 - apply andb_true_iff in L as [A B];destruct N as [M N];specialize(IHq1 A f w k M);specialize(IHq2 B f w k N).
   pose proof(prefix_mono (arity q1) (Nat.max (arity q1)(arity q2)) w ltac:(lia));
   pose proof(prefix_mono (arity q2) (Nat.max (arity q1)(arity q2)) w ltac:(lia));cbn [agents];nia.
 - apply andb_true_iff in L as [A B];destruct N as [M N];specialize(IHq1 A f w k M);specialize(IHq2 B f w k N).
   pose proof(prefix_mono (arity q1) (Nat.max (arity q1)(arity q2)) w ltac:(lia));
   pose proof(prefix_mono (arity q2) (Nat.max (arity q1)(arity q2)) w ltac:(lia));pose proof(concat_mass (build q1 f w) (build q2 f w));nia.
 - repeat rewrite andb_true_iff in L;destruct L as [[[A B] U] R];apply Nat.leb_le in U,R.
   destruct N as [K [M N]];specialize(IHq1 A f w k M).
   set (v:=accumulate q2 f w (build q1 f w)).
   assert(G:forall j,j<=read f count->agents(v j)<=material q1 k+uses q1*prefix_mass (arity q1) w+j*(1+material q2 k)).
   { intros j;induction j;intro J;[cbn;lia|].
     specialize(IHj ltac:(lia));specialize(IHq2 B (j::f) (v j::w) k (N j ltac:(lia))).
     change (agents (v (S j))) with (agents(build q2 (j::f) (v j::w))).
     pose proof(prefix_mono (arity q2) 1 (v j::w) R);cbn [prefix_mass] in H;rewrite Nat.mul_succ_l;nia. }
   change (agents(v(read f count))<=material q1 k+k*(1+material q2 k)+uses q1*prefix_mass (arity q1) w).
   specialize(G (read f count) ltac:(lia));nia.
 - apply andb_true_iff in L as [A B];destruct N as [M N];specialize(IHq1 A f w k M);specialize(IHq2 B f w k N).
   pose proof(prefix_mono (arity q1) (Nat.max (arity q1)(arity q2)) w ltac:(lia));
   pose proof(prefix_mono (arity q2) (Nat.max (arity q1)(arity q2)) w ltac:(lia));destruct (_=?0);nia.
Qed.
