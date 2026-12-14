From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetGates PRAMProgram PRAMGeneratorMachine
 RAMScalarKernel RAMScalarLocality.
Import ListNotations.

(** A scalar control presents one principal port to a data constructor.
    Repeated inspections use distinct controls, including when a returned
    Boolean has a bit followed by its end marker. *)
Inductive reply:=ret|add_bit|sub_one|split|double_root|square|compare_root|decide|normalize.
Definition reply_ports r:=match r with ret=>0|add_bit|sub_one|split|normalize=>1
 |double_root|decide=>2|square|compare_root=>3 end.
Inductive subtask:=alu(op:arithmetic)|copy|trim.
Inductive output:=answer|counting|expanding|descending|ascending|send(p:subtask)(r:reply).
Definition output_ports o:=match o with answer=>1|send _ r=>S(reply_ports r)|_=>2 end.
Inductive control:=start(op:opcode)|count|expand|down|up|resume(r:reply)|low_first|low_second|flag_bit|flag_end.
Definition controls c:=match c with
 |start half|start bit_depth=>0|start _=>1|count|expand|down|up=>1|resume r=>reply_ports r|low_first|low_second|flag_bit|flag_end=>2 end.
Inductive net:=meet (c:control)(p:tree)(aux:list tree)|settled(o:output)(args:list tree).
Definition rule c h:option net:=
 let a:=Wire 0 in let b:=Wire 1 in let d:=Wire 2 in let e:=Wire 3 in let f:=Wire 4 in
 let unit:=NetWords.Bit true Nil in let tag:=fun p k x regs=>settled(send p k)(x::regs) in
 match c,h with
 |start increment,E=>Some(tag (alu Plus) ret (Cell a unit) [])
 |start add,E=>Some(tag (alu Plus) ret a [])|start subtract,E=>Some(tag (alu Minus) ret a [])
 |start multiply,E=>Some(tag (alu Times) ret a [])|start half,E=>Some(tag trim ret Nil [])
 |start half,Digit _=>Some(tag trim ret a [])|start square_root,E=>Some(settled descending [a;Nil])
 |start bit_depth,E=>Some(settled answer [unit])|start bit_depth,Digit x=>Some(settled counting [NetWords.Bit x a;Nil])
 |start two_power,E=>Some(settled expanding [a;unit])|start to_unary,E=>Some(settled expanding [a;Nil])
 |count,E=>Some(settled answer [a])|count,Digit _=>Some(tag (alu Plus) add_bit (Cell b unit) [a])
 |expand,E=>Some(settled answer [a])|expand,Digit x=>Some(tag (alu Minus) sub_one (Cell (NetWords.Bit x a) unit) [b])
 |down,E=>Some(settled ascending [Nil;a])|down,Digit x=>Some(tag copy split (NetWords.Bit x a) [b])
 |up,E=>Some(settled answer [a])|up,C=>Some(tag copy double_root d [a;b])
 |resume ret,L=>Some(settled answer [a])|resume add_bit,L=>Some(settled counting [b;a])
 |resume sub_one,L=>Some(settled expanding [a;NetWords.Bit false b])
 |resume split,C=>Some(meet low_first a [b;d])
 |low_first,E=>Some(settled descending [Nil;Cell a b])|low_first,Digit _=>Some(meet low_second a [b;d])
 |low_second,E=>Some(settled descending [Nil;Cell a b])|low_second,Digit _=>Some(settled descending [a;Cell b d])
 |resume double_root,C=>Some(tag copy square (NetWords.Bit true b) [a;d;e])
 |resume square,C=>Some(tag (alu Times) compare_root (Cell a b) [d;e;f])
 |resume compare_root,L=>Some(tag (alu Smaller) decide (Cell d a) [b;e])
 |resume decide,L=>Some(meet flag_bit a [b;d])
 |flag_bit,E=>Some(tag trim normalize (NetWords.Bit true a) [b])
 |flag_bit,Digit _=>Some(meet flag_end a [b;d])|flag_end,E=>Some(tag trim normalize (NetWords.Bit false a) [b])
 |resume normalize,L=>Some(settled ascending [a;b])|_,_=>None end.
Definition boundary g:=match g with meet _ x regs=>wires x++flat_map wires regs|settled _ regs=>flat_map wires regs end.
Definition size g:=match g with meet _ x regs=>1+agents x+fold_right Nat.add 0 (map agents regs)
 |settled _ regs=>1+fold_right Nat.add 0 (map agents regs) end.
Definition proper g:=match g with meet c _ regs=>length regs=controls c|settled o regs=>length regs=output_ports o end.
Theorem linear_rules c h g:rule c h=Some g->
 Permutation (boundary g)(seq 0 (arity h+controls c)) /\ size g<=6 /\ proper g.
Proof.
 destruct c as [op| | | | |r| | | | ];try destruct op;try destruct r;destruct h;cbn [rule];intro R;try discriminate;
 inversion R;subst;clear R.
 all: split;[apply NoDup_Permutation|cbn;split;[lia|reflexivity]].
 all: try solve[repeat constructor;cbn;intuition congruence];cbn;intuition congruence.
Qed.
Definition plug_net env g:=match g with meet c x regs=>meet c (plug env x) (map (plug env) regs)
 |settled o regs=>settled o (map (plug env) regs) end.
Definition fire g:=match g with
 |meet c x regs=>match NetWords.inspect x with
  |Some(h,children)=>if length regs=?controls c then option_map (plug_net(children++regs)) (rule c h) else None
  |None=>None end|_=>None end.
Inductive path:net->nat->net->Prop:=same g:path g 0 g
 |step g r n z:fire g=Some r->path r n z->path g (S n) z.
Definition entry op x:=match op with half|bit_depth=>meet(start op)x []|_=>meet(start op)Nil [x] end.
Definition active k:=match k with result=>ret|counted _=>add_bit|expanded _=>sub_one|split_root _=>split
 |copy_candidate _ _=>double_root|multiply_candidate _ _ _=>square|compare_candidate _ _ _=>compare_root
 |choose_digit _ _=>decide|normalized _=>normalize end.
Definition carry k:=match k with result=>[]|counted x|expanded x=>[x]|split_root st|normalized st=>[chain st]
 |copy_candidate n st|choose_digit n st=>[n;chain st]|multiply_candidate x n st|compare_candidate x n st=>[x;n;chain st] end.
Definition packet xs:=match xs with [x]=>Leaf x|[x;y]=>Cell x y|_=>Nil end.
Definition project (s:RAMScalarKernel.state):option net:=match s with
 |out x=>Some(settled answer[x])|count_bits x y=>Some(settled counting [x;y])
 |RAMScalarKernel.expand x y=>Some(settled expanding [x;y])|RAMScalarKernel.down x st=>Some(settled descending[x;chain st])
 |RAMScalarKernel.up x st=>Some(settled ascending [x;chain st])|compute k t=>
 match t with Job(Compute op)x []=>Some(settled(send(alu op)(active k))(x::carry k))
 |Job(Local Dup)x []=>Some(settled(send copy(active k))(x::carry k))
 |Wait StripZeros(Job ReverseBits x [Nil])=>Some(settled(send trim(active k))(x::carry k))
 |_=>None end end.
Definition at_host s:=match s with out _=>None|count_bits x y=>Some(meet count x [y])
 |RAMScalarKernel.expand x y=>Some(meet expand x [y])|RAMScalarKernel.down x st=>Some(meet down x [chain st])
 |RAMScalarKernel.up x st=>Some(meet up (chain st) [x])|compute k (Done xs)=>Some(meet(resume(active k))(packet xs)(carry k))
 |_=>None end.
Ltac reductions:=refine(ex_intro _ _ (ex_intro _ _ (conj _ (conj _ eq_refl))));[repeat first [apply same|eapply step;[reflexivity|]]|lia].
Lemma start_exact op x:bit_head x->exists n g,path(entry op x)n g /\n<=1 /\project(boot op x)=Some g.
Proof. destruct op;intro W;try (destruct x;try contradiction);reductions. Qed.
Lemma reply_exact k xs:reply_shape k xs->exists n g,path(meet(resume(active k))(packet xs)(carry k))n g /\
 n<=3 /\project(ready k xs)=Some g.
Proof.
 destruct k;destruct xs as [|x [|y [|z zs]]];cbn [reply_shape];try contradiction;intro OK.
 all: try reductions.
 - destruct x;try contradiction;try reductions.
   match type of OK with low_pair (NetWords.Bit _ ?t)=>destruct t end;try contradiction;reductions.
 - destruct x;try contradiction;try reductions.
   match type of OK with bit_result (NetWords.Bit _ ?t)=>destruct t end;try contradiction;reductions.
Qed.
Lemma host_exact s start_net:outer_shape s->at_host s=Some start_net->
 (match s with RAMScalarKernel.expand x _|RAMScalarKernel.down x _=>bit_head x|_=>True end)->
 exists n g,path start_net n g /\n<=3 /\project(fst(next s))=Some g.
Proof.
 destruct s as [x|x y|x y|x st|x st|k t];intros OK P Word;cbn [at_host] in P;try discriminate;
 inversion P;subst;clear P;try (destruct x;try contradiction;reductions).
 - destruct st;reductions.
 - destruct t;try contradiction;injection H0 as <-;apply reply_exact,OK.
Qed.
