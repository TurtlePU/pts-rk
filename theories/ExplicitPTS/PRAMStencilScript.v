From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetBatch PRAMSourceTape PRAMStencil PRAMGeneratorMachine PRAMScriptCost PRAMScriptAssembly.
Import ListNotations.
Definition left:=native(Op Left).
Definition right:=native(Op Right).
Definition keep:=native(Op Identity).
Definition environment f wires:=Cell (chain (map nat_word f)) (chain wires).
Definition coordinate (field:bool) i:=compose (if field then left else right) (select i).
Definition combine (op:opcode) a b:=compose (fork a b) (external op).
Fixpoint arithmetic s:=match s with
 |constant n=>literal (nat_word n)|input i=>coordinate true i
 |succ x=>compose (arithmetic x) (external increment)
 |plus x y=>combine add (arithmetic x) (arithmetic y)|minus x y=>combine subtract (arithmetic x) (arithmetic y)
 |times x y=>combine multiply (arithmetic x) (arithmetic y)
 |halve x=>compose (arithmetic x) (external half)|root x=>compose (arithmetic x) (external square_root)
 |depth x=>compose (arithmetic x) (external bit_depth)|power x=>compose (arithmetic x) (external two_power) end.
Definition state j E acc:=Cell (nat_word j) (Cell E acc).
Definition index:=left.
Definition saved:=compose right left.
Definition output:=compose right right.
Definition next_index:=compose index (external increment).
Definition scoped:=fork (fork index (compose saved left)) (fork output (compose saved right)).
Definition repeat_step p:=fork next_index (fork saved (compose scoped p)).
Definition seed_clock x:=compose (arithmetic x) (external to_unary).
Definition seed_state p:=fork (literal (nat_word 0)) (fork keep p).
Fixpoint emit q:=match q with
 |fixed t=>literal t|word s=>arithmetic s|unary s=>seed_clock s|slot i=>coordinate false i
 |pair a b=>fork (emit a) (emit b)|join a b=>compose (fork (emit a) (emit b)) append
 |loop s i b=>compose (fork (seed_clock s) (seed_state (emit i))) (compose (iterate (repeat_step (emit b))) output)
 |zero_case s a b=>compose (fork (arithmetic s) keep) (choice (emit a) (emit b)) end.
Definition unary_value op n:=match op with increment=>S n|half=>n/2|square_root=>Nat.sqrt n|bit_depth=>PRAMScan.scan_depth n|two_power=>2^n|_=>0 end.
Definition binary_value op x y:=match op with add=>x+y|subtract=>x-y|multiply=>x*y|_=>0 end.
Inductive instance:opcode->tree->tree->Prop:=
|one op n:In op [increment;half;square_root;bit_depth;two_power]->instance op (nat_word n) (nat_word(unary_value op n))
|two op n m:In op [add;subtract;multiply]->instance op (Cell (nat_word n) (nat_word m)) (nat_word(binary_value op n m))
|expand n:instance to_unary (nat_word n) (port_node n).
Definition price (op: nat->nat) x y:=op (agents x+agents y).
Definition available e (op:nat->nat):=forall o x y,instance o x y->@executes e (external o) x y (price op x y).
Lemma fields_copy f:Forall copyable (map nat_word f).
Proof. induction f;cbn;auto using Forall,number_copy. Qed.
Lemma env_copy f w:Forall copyable w->copyable(environment f w).
Proof. intro W;constructor;apply copyable_chain;auto using fields_copy. Qed.
Lemma map_nth f i:nth i (map nat_word f) Nil=nat_word(nth i f 0).
Proof. revert i;induction f;intros [];cbn;auto. Qed.
Section Evaluation.
Context {e:engine} (op:nat->nat) (H:available e op).
Local Notation run:=(@executes e).
Lemma project_field f w i:Forall copyable w->run (coordinate true i) (environment f w) (nat_word(nth i f 0)) (20*(1+agents(environment f w))).
Proof. intro W;rewrite <-map_nth;eapply weaken;[eapply seq;[apply project_left,copyable_chain;exact W|apply lookup,fields_copy]|cbn [environment agents];lia]. Qed.
Lemma project_wire f w i:Forall copyable w->run (coordinate false i) (environment f w) (nth i w Nil) (20*(1+agents(environment f w))).
Proof. intro W;eapply weaken;[eapply seq;[apply project_right,copyable_chain,fields_copy|apply lookup;exact W]|cbn [environment agents];lia]. Qed.
Definition num f s:=nat_word(read f s).
Definition arith_one f x s:=price op (num f x) (num f s).
Definition arith_two f x y s:=price op (Cell (num f x) (num f y)) (num f s).
Fixpoint arith_cost s f w:=let shared:=20*(1+agents(environment f w)) in match s with
 |constant _|input _=>shared
 |succ x|halve x|root x|depth x|power x=>2+arith_cost x f w+arith_one f x s
 |plus x y|minus x y|times x y=>11+3*agents(environment f w)+arith_cost x f w+arith_cost y f w+arith_two f x y s end.
Lemma arithmetic_at s:forall f w,Forall copyable w->run (arithmetic s) (environment f w) (num f s) (arith_cost s f w).
Proof.
 induction s;intros f w W;cbn [arith_cost arithmetic].
 all: try solve [eapply weaken;[apply fixed_tree,env_copy;exact W|lia]].
 all: try solve [now apply project_field].
 all: try solve [eapply seq;[apply IHs;exact W|apply H;apply one;cbn;tauto]].
 all: eapply weaken;[apply seq with(y:=Cell (num f s1) (num f s2));[apply fan;auto using env_copy|apply H;apply two;cbn;tauto]|unfold arith_two;lia].
Qed.
End Evaluation.
