From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit NetEnv NetProgram NetStore
 NetSourceBanks PRAMSourceTape PRAMPatternRules PRAMCodePattern RAMSourceContexts.
Import ListNotations.
Definition before d:=packed 0 [d].
Definition past:=packed 1 [].
Definition mark_node f:=match f with Before d=>before d|Past=>past end.
Definition loop_node l f i b:=packed 0 [l;f;i;b].
Definition select_node l f xs out p b:=packed 1 [l;f;xs;out;p;b].
Definition finish_node c b p:=packed 2 [c;b;p].
Definition done_node c p:=packed 3 [c;p].
Definition code_list b:=chain(map PRAMCodePattern.encode b).
Definition picture s:=match s with
 |Loop l f i b=>loop_node l (mark_node f) i(code_list b)
 |Selector l f todo out p b=>select_node l(mark_node f)todo out(encode p)(code_list b)
 |Finish c b p=>finish_node c(code_list b)(encode p)|Done c p=>done_node c(encode p)end.
Inductive site:=found|before_dst|after_dst|end_ports|read_bit|end_selector|push_field|end_fields.
Definition row r:tree*tree:=let a:=Wire 0 in let b:=Wire 1 in let c:=Wire 2 in let d:=Wire 3 in
 let e:=Wire 4 in let f:=Wire 5 in let bit:=NetWords.Bit false in match r with
 |found=>(loop_node(bit a)(before Nil)b c,loop_node a past(bit b)(Cell(encode fresh)c))
 |before_dst=>(loop_node(bit a)(before(bit b))c d,select_node a(before b)c(bit Nil)(encode(Op Left))d)
 |after_dst=>(loop_node(bit a)past b c,select_node a past b(bit Nil)(encode(Op Left))c)
 |end_ports=>(loop_node Nil past a b,finish_node a b(encode(Op Drop)))
 |read_bit=>(select_node a b(bit c)d e f,select_node a b c(bit d)(Cell(encode(Op Right))e)f)
 |end_selector=>(select_node a b Nil c d e,loop_node a b c(Cell(Cell(encode(Op Left))d)e))
 |push_field=>(finish_node a(Cell b c)d,finish_node a c(fan_node b d))
 |end_fields=>(finish_node a Nil b,done_node a b)end.
Definition chosen s:=match s with
 |Loop(NetWords.Bit false l)(Before Nil)i back=>Some(found,[l;i;code_list back])
 |Loop(NetWords.Bit false l)(Before(NetWords.Bit false d))i back=>Some(before_dst,[l;d;i;code_list back])
 |Loop(NetWords.Bit false l)Past i back=>Some(after_dst,[l;i;code_list back])|Loop Nil Past i back=>Some(end_ports,[i;code_list back])
 |Selector l f(NetWords.Bit false xs)out p back=>Some(read_bit,[l;mark_node f;xs;out;encode p;code_list back])
 |Selector l f Nil out p back=>Some(end_selector,[l;mark_node f;out;encode p;code_list back])
 |Finish n(p::ps)rest=>Some(push_field,[n;encode p;code_list ps;encode rest])
 |Finish n [] rest=>Some(end_fields,[n;encode rest])|_=>None end.
Theorem linear_row r:linear(row r).
Proof.
 destruct r;split;cbn;try apply Permutation_refl;try solve[repeat constructor;cbn;intuition congruence].
 all:apply NoDup_Permutation;try solve[repeat constructor;cbn;intuition congruence];cbn;intuition congruence.
Qed.
Lemma selection s: match chosen s with Some(r,env)=>plug env(fst(row r))=picture s /\plug env(snd(row r))=picture(step s)
 |None=>step s=s end.
Proof.
 destruct s as [l f i back|l f t o p back|c back pc|c pc].
 - destruct l;try destruct f;try destruct b;try (destruct dest);try destruct b;split||idtac;reflexivity.
 - destruct t;try destruct b;split||idtac;reflexivity.
 - destruct back;split;reflexivity.
 - reflexivity.
Qed.
Theorem covered s:step s=s \/ exists r,realizes(row r)(picture s)(picture(step s)).
Proof. pose proof(selection s)as P;destruct(chosen s)as [[r env]|];[right;exists r,env;exact P|auto]. Qed.
Definition all_sites:=map row [found;before_dst;after_dst;end_ports;read_bit;end_selector;push_field;end_fields].
Lemma member r:In(row r)all_sites.
Proof. unfold all_sites;apply in_map;destruct r;cbn;tauto. Qed.
Lemma physical s n t:steps s n t->exists a,a<=n /\path all_sites(picture s)a(picture t).
Proof. induction 1;[exists 0;split;constructor|];eapply precedes;[|exact IHsteps].
 destruct(covered s)as [S|[r E]];[left;now rewrite S|right;exists(row r);auto using member].
Qed.
Theorem store_program n d:d<n->exists v,path all_sites(picture(Loop(port_node n)(Before(port_node d))Nil []))v
 (picture(Done(port_node n)(store_code n d))) /\v<=(n+3)^2.
Proof. intro Fit;destruct(NetSourceBanks.store_program _ _ Fit)as [t [Run T]];destruct(physical _ _ _ Run)as [v [V P]];exists v;split;[exact P|lia]. Qed.
