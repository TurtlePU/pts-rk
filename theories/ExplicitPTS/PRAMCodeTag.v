From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit NetNativeRules NetCircuitSymbols
 PRAMCircuitRules PRAMCircuitLocal PRAMCodeReadback PRAMCodePattern PRAMPortData RAMPortGraph.
Import ListNotations.
Set Universe Polymorphism.
Inductive symbol:=Data(h:head)|Code(o:PRAMCircuitRules.op)|Ready|Tagged
 |Start|Read|Gate|Count(i:nat)|Fields(i:nat)|EndFields(i:nat)|First(b:bool)|Second(b:bool).
Definition aux s:=match s with Data h=>NetWords.arity h|Code o=>code_ports o|Ready|Tagged|Start|Read|Gate|Fields _=>1|_=>2 end.
Definition positive s:=match s with Data _|Code _|Ready|Tagged=>true|_=>false end.
Definition word_gate n:=(n=?5)||(n=?6).
Definition atom_id n:=PRAMCircuitRules.symbol(Op(gate_at n Nil)).
Definition pair_tag(b:bool):=if b then sequence else PRAMCircuitRules.parallel.
Definition announce {A:Set} op xs(o:RAMPortGraph.term symbol A):=equation(node Tagged[node(Code op)xs])o.
Definition body p n:option(graph symbol nat):=let a:=var 0 in let b:=var 1 in let u:=var 2 in
 match p,n with
 |Ready,Start=>Some(equation a(node Read[b]))
 |Data C,Read=>Some(equation a(node Read[node(First true)[b;u]]))
 |Data F,Read=>Some(equation a(node Read[node(First false)[b;u]]))
 |Data L,Read=>Some(equation a(node Gate[b]))
 |Data C,Gate=>Some(equation a(node(Count 0)[b;u]))
 |Data(Digit false),Count i=>if i<?24 then Some(equation a(node(Count(S i))[b;u]))else None
 |Data E,Count i=>Some(equation a(node(Fields i)[b]))
 |Data E,Fields i=>if word_gate i then None else Some(announce(atom_id i)[]a)
 |Data C,Fields i=>if word_gate i then Some(equation b(node(EndFields i)[a;u]))else None
 |Data E,EndFields i=>if word_gate i then Some(announce(atom_id i)[a]b)else None
 |Tagged,First way=>Some(equation b(node Read[node(Second way)[a;u]]))
 |Tagged,Second way=>Some(announce(pair_tag way)[b;a]u)
 |_,_=>None end.
Definition within s:=match s with Count i|Fields i|EndFields i=>i<?25|_=>true end.
Definition table(p n:symbol):=if within p && within n then body p n else None.
Definition numbers:=seq 0 25.
Definition labels:=map Data heads++map Code codes++[Ready;Tagged;Start;Read;Gate;First true;First false;Second true;Second false]++
 map Count numbers++map Fields numbers++map EndFields numbers.
Lemma listed s:within s=true->In s labels.
Proof. unfold labels;repeat rewrite in_app_iff;destruct s;cbn [within];intro W;try apply Nat.ltb_lt in W;
 repeat match goal with b:bool|-_=>destruct b end;
 try solve[left;apply in_map,all_heads|right;left;apply in_map,codes_complete|right;right;left;cbn;tauto].
 all:right;right;right;try solve[left;apply in_map,in_seq;lia|right;left;apply in_map,in_seq;lia|right;right;apply in_map,in_seq;lia].
Qed.
Definition checked p n:=match table p n with None=>true|Some g=>positive p&&negb(positive n)&&
 conserved(free_names g)(seq 0(aux p+aux n))&&NetPortNative.bound_ok g&&graph_arity aux g&&(size g<=?4)end.
Lemma checked_labels:forallb(fun p=>forallb(checked p)labels)labels=true. Proof. vm_compute;reflexivity. Qed.
Theorem signature:rules_well_formed positive aux table 4.
Proof. intros p n g R;assert(K:within p && within n=true)by(unfold table in R;destruct(within p && within n);congruence).
 apply andb_true_iff in K as [P N];pose proof(proj1(forallb_forall _ _)checked_labels p(listed _ P))as C;pose proof(proj1(forallb_forall _ _)C n(listed _ N))as X;
 unfold checked in X;rewrite R,!andb_true_iff,negb_true_iff,Nat.leb_le in X;destruct X as [[[[[W G] L] B] A] Z];repeat split;auto using conservation,NetPortNative.internal_ok. Qed.
Definition raw {A:Set}: (nat->RAMPortGraph.term symbol A)->tree->RAMPortGraph.term symbol A:=datum Data.
Fixpoint program {A:Set}(f:nat->RAMPortGraph.term symbol A)(p:code):RAMPortGraph.term symbol A:=
 node(Code(PRAMCircuitRules.symbol p))(match p with Seq a b|Par a b=>[program f a;program f b]
 |Op(Literal w)|Op(BroadcastWord w)=>[raw f(stream w)]|_=>[]end).
