From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetALU NetPropagate NetGates NetVector
 NetNumerals PRAMProgram PRAMSourceTape PRAMGeneratorMachine.
Import ListNotations.

(** All unbounded operands live on bit chains. A root frame saves one
    physical copy of an operand while the next frame removes its two low
    bits. The upward pass tests the odd candidate by multiplication. *)
Inductive continuation:=
 |result|counted (rest:tree)|expanded (back:tree)|split_root (stack:list tree)
 |copy_candidate (n:tree) (stack:list tree)|multiply_candidate (s n:tree) (stack:list tree)
 |compare_candidate (s n:tree) (stack:list tree)|choose_digit (s:tree) (stack:list tree)|normalized (stack:list tree).
Inductive state:=
 |out (x:tree)|count_bits (remaining total:tree)|expand (remaining back:tree)
 |down (remaining:tree) (stack:list tree)|up (root:tree) (stack:list tree)|compute (k:continuation) (t:task).
Definition one:=NetWords.Bit true Nil.
Definition pair_op op x y:=Job (Compute op) (Cell x y) [].
Definition duplicate x:=Job (Local Dup) x [].
Definition digit (x:tree):=match x with NetWords.Bit _ _=>true|_=>false end.
Definition tail (x:tree):=match x with NetWords.Bit _ t=>t|_=>Nil end.
Definition ready k xs:=match k,xs with
 |result,[x]=>out x |counted rest,[total]=>count_bits rest total|expanded back,[remaining]=>expand remaining (NetWords.Bit false back)
 |split_root stack,[x;n]=>down (tail (tail x)) (n::stack)
 |copy_candidate n stack,[s;x]=>compute (multiply_candidate s n stack) (duplicate (NetWords.Bit true x))
 |multiply_candidate s n stack,[x;y]=>compute (compare_candidate s n stack) (pair_op Times x y)
 |compare_candidate s n stack,[square]=>compute (choose_digit s stack) (pair_op Smaller n square)
 |choose_digit s stack,[is_small]=>compute (normalized stack) (cell_operation Normalize (NetWords.Bit (negb (digit is_small)) s))
 |normalized stack,[r]=>up r stack |_,_=>out Nil end.
Definition boot (op:opcode) x:=match op with
 |increment=>compute result (pair_op Plus x one)
 |add=>compute result (Job (Compute Plus) x []) |subtract=>compute result (Job (Compute Minus) x [])
 |multiply=>compute result (Job (Compute Times) x [])
 |half=>compute result (cell_operation Normalize (tail x))
 |square_root=>down x []
 |bit_depth=>match x with Nil=>out one|_=>count_bits x Nil end
 |two_power=>expand x one |to_unary=>expand x Nil end.
Definition next s:=match s with
 |out x=>(out x,0)
 |count_bits Nil total=>(out total,1)
 |count_bits (NetWords.Bit _ rest) total=>(compute (counted rest) (pair_op Plus total one),1)
 |expand Nil back=>(out back,1)
 |expand x back=>(compute (expanded back) (pair_op Minus x one),1)
 |down Nil stack=>(up Nil stack,1)|down x stack=>(compute (split_root stack) (duplicate x),1)
 |up x []=>(out x,1)|up x (n::stack)=>(compute (copy_candidate n stack) (duplicate x),1)
 |compute k (Done xs)=>(ready k xs,1)|compute k t=>let '(u,w):=NetControl.tick t in (compute k u,w)
 |_ =>(out Nil,1) end.
Definition inspect s:=match s with out x=>Some x|_=>None end.
Definition machine:=Engine state boot inspect next.
Inductive path:state->nat->nat->state->Prop:=
 |same s:path s 0 0 s
 |step s t u d v w:inspect s=None->next s=(t,w)->path t d v u->path s (S d) (w+v) u.
Lemma append s d v t:path s d v t->forall e a z,path t e a z->path s (d+e) (v+a) z.
Proof. induction 1;intros;cbn [Nat.add];auto;rewrite <-Nat.add_assoc;eapply step;eauto. Qed.
Lemma once s t:inspect s=None->next s=(t,1)->path s 1 1 t.
Proof. intros;eapply step with (w:=1);eauto using same. Qed.
Lemma job_path k t d v xs:trace t d v xs->path (compute k t) (S d) (S v) (ready k xs).
Proof.
 induction 1 as [xs|t s d w v xs Live Tick Go IH];[apply once;reflexivity|].
 replace (S(v+w)) with (v+S w) by lia;eapply step with (w:=v);[reflexivity| |exact IH].
 destruct t;try (exfalso;eapply Live;reflexivity);cbn [next];rewrite Tick;reflexivity.
Qed.
