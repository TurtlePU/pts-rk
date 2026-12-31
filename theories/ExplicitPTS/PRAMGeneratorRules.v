From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetCircuit PRAMStencil PRAMStencilScript
 PRAMSourceTape PRAMScriptCost PRAMScriptAssembly PRAMWireGrade PRAMGeneratorMachine PRAMWireControl PRAMStaticSites.
Import ListNotations.
Inductive entry:=beginning (p:script)|seeking (i:nat)|collecting|restoring|choosing (yes no:script)|iterating (p:script)
 |return_after (p:script)|return_right (p:script)|return_left|return_value|return_join|return_again (p:script).
Definition inputs c:=match c with beginning (both _ _)|beginning PRAMGeneratorMachine.append|beginning (choice _ _)|beginning (iterate _)=>0
 |beginning _=>1|seeking _=>0|collecting=>2|restoring=>1|choosing _ _|iterating _=>1
 |return_after _=>1|return_right _|return_left|return_join|return_again _=>2|return_value=>1 end.
Inductive exit:=answer|invoke (p:script)|native_job (c:code)|scalar_job(op:opcode)|lookup (i:nat)
 |gather_output|restore_output|choice_output(p q:script)|loop_output(p:script).
Definition outputs z:=match z with gather_output=>3|restore_output|choice_output _ _|loop_output _=>2|_=>1 end.
Definition instruction:= (exit*list tree*list frame)%type.
Definition spine b x:=match b with after _=>[]|right_operand _ y|left_value y|substitute y|next_iteration _ y=>[y]|restore_join a y=>[a;y]end++x.
Definition fields (g:instruction):=let '(op,r,k):=g in r++fold_right spine [] k.
Definition charge (g:instruction):=let '(_,r,ks):=g in 1+length ks+fold_right Nat.add 0(map agents(fields g)).
Definition whole h:=match h with E=>Nil|B=>Blank|Digit b=>NetWords.Bit b(Wire 0)|L=>Leaf(Wire 0)
 |C=>Cell(Wire 0)(Wire 1)|F=>Fork(Wire 0)(Wire 1)|KL=>LeftFrame(Wire 0)(Wire 1)|KR=>RightFrame(Wire 0)(Wire 1)(Wire 2)|KD=>LastFrame(Wire 0)end.
Definition rule c h:option instruction:=let a:=Wire 0 in let b:=Wire 1 in let d:=Wire 2 in let e:=Wire 3 in
 let erase x k:=Some(native_job(Op Drop),[x],k) in
 match c,h with
 |beginning(native p),E=>Some(native_job p,[a],[])|beginning(external op),E=>Some(scalar_job op,[a],[])
 |beginning(literal t),E=>erase a [substitute t]|beginning(select i),E=>Some(lookup i,[a],[])
 |beginning(compose p q),E=>Some(invoke p,[a],[after q])|beginning(both p q),C=>Some(invoke p,[a],[right_operand q b])
 |beginning PRAMGeneratorMachine.append,C=>Some(gather_output,[a;b;Nil],[])
 |beginning(choice p q),C=>Some(choice_output p q,[a;b],[])|beginning(iterate p),C=>Some(loop_output p,[a;b],[])
 |seeking _,E=>Some(answer,[Nil],[])|seeking 0,C=>erase b [substitute a]
 |seeking (S j),C=>erase a [substitute b;after(select j)]
 |collecting,C=>Some(gather_output,[b;d;Cell a e],[])|collecting,E=>Some(restore_output,[b;a],[])
 |collecting,h=>erase (whole h) [restore_join(Wire(S(NetWords.arity h)))(Wire(NetWords.arity h))]
 |restoring,E=>Some(answer,[a],[])|restoring,C=>Some(restore_output,[b;Cell a d],[])
 |choosing p _,E=>Some(invoke p,[a],[])|choosing _ q,h=>erase(whole h)[substitute(Wire(NetWords.arity h));after q]
 |iterating _,E=>Some(answer,[a],[])|iterating p,Digit false=>Some(invoke p,[b],[next_iteration p a])
 |return_after p,E=>Some(invoke p,[a],[])|return_right p,E=>Some(invoke p,[b],[left_value a])
 |return_left,E=>Some(answer,[Cell b a],[])|return_value,E=>Some(answer,[a],[])
 |return_join,E=>Some(restore_output,[a;b],[])|return_again p,E=>Some(loop_output p,[b;a],[])
 |_,_=>None end.
Definition installed c:=match c with beginning(literal t)=>copyable t|_=>True end.
Definition static_size c:=match c with beginning(literal t)=>agents t|_=>0 end.
Lemma no_wires t:copyable t->wires t=[].
Proof. induction 1;cbn;rewrite ?IHcopyable,?IHcopyable1,?IHcopyable2;reflexivity. Qed.
Lemma value_plug t:copyable t->forall env,plug env t=t.
Proof. induction 1;cbn;intros;congruence. Qed.
Theorem linear_rules c h g:installed c->rule c h=Some g->
 Permutation(flat_map wires(fields g))(List.seq 0 (NetWords.arity h+inputs c)) /\ charge g<=static_size c+6 /\
 let '(o,args,_) :=g in length args=outputs o.
Proof.
 destruct c as [p|i| | |p q|p|p|p| | | |p].
 1:destruct p as [code|op|value|index|s t|s t| |s t|s].
 all:try destruct i.
 all:destruct h as [| |bit| | | | | | ];try destruct bit;cbn [rule];intros Closed R;try discriminate;inversion R;subst;clear R.
 all: cbn [fields charge inputs outputs spine wires whole static_size agents NetWords.arity length map flat_map fold_right List.seq List.app Nat.add].
 all: try match goal with C:installed(beginning(literal ?v))|-_=>rewrite (no_wires _ C) end.
 all: split;[apply NoDup_Permutation|split;[lia|reflexivity]].
 all: try solve[repeat constructor;cbn;intuition congruence];cbn;intuition congruence.
Qed.
