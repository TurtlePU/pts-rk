From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixReplyTraversal RadixOpenPorts RadixVerdict.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Connect|Begin|See|DropL|PeekR|DropR|ReadL|ReadR|Test(b:bool)|Take(c a:bool)|Final(c:bool)
 |First|Second(c:bool)|Answer(b:bool)|Erase|Park|Return(b:bool).
Inductive symbol:Set:=S(s:RadixPorts.symbol)|C(c:cmd).
Definition positive s:=match s with S s=>RadixPorts.positive s|C(Answer _)=>true|C _=>false end.
Definition arity s:=match s with S s=>RadixPorts.aux s|C (Answer _)=>0
 |C Erase|C(Return _)|C Begin|C (Final _)|C(Second _)=>1|C DropL|C DropR=>3|C _=>2 end.
Definition v:=@var symbol nat.
Definition c {A:Set} b(xs:list(term symbol A)):=node(C b)xs.
Definition fork {A:Set} (x y:term symbol A):=node(S RadixPorts.Branch)[x;y].
Definition parallel:graph symbol nat:=let a:=fun i=>@var symbol(option nat)(Some i)in fresh(beside
 (equation(fork(a 0)(a 1))(c Begin[c First[var None;a 3]]))(equation(a 2)(c Begin[var None]))).
Definition erase_fork:graph symbol nat:=let a:=fun i=>@var symbol(option nat)(Some i)in fresh(beside
 (equation(a 0)(c Erase[c First[var None;a 2]]))(equation(a 1)(c Erase[var None]))).
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |S RadixPorts.Branch,C Erase|S RadixPorts.Single,C Erase=>Some erase_fork
 |S(RadixPorts.Digit _),C Erase=>Some(equation(v 0)(c Erase[v 1]))
 |S RadixPorts.EndKey,C Erase=>Some(equation(c(Answer true)[])(v 0))
 |C(Answer b),C Park=>Some(equation(v 0)(c Erase[c(Return b)[v 1]]))
 |C(Answer true),C(Return b)=>Some(equation(c(Answer b)[])(v 0))
 |S RadixPorts.Branch,C Connect=>Some(equation(fork(fork(v 0)(v 1))(v 2))(c Begin[v 3]))
 |S RadixPorts.Branch,C Begin=>Some(equation(v 0)(c See[v 1;v 2]))
 |S RadixPorts.Branch,C See=>Some parallel
 |S RadixPorts.Single,C See=>Some(equation(v 0)(c DropL[v 1;v 2;v 3]))
 |S RadixPorts.EndKey,C DropL=>Some(equation(v 1)(c PeekR[v 0;v 2]))
 |S RadixPorts.Single,C PeekR=>Some(equation(v 0)(c DropR[v 1;v 2;v 3]))
 |S RadixPorts.EndKey,C DropR=>Some(equation(v 1)(c ReadL[v 0;v 2]))
 |S(RadixPorts.Digit _),C ReadL=>Some(equation(v 1)(c ReadR[v 0;v 2]))
 |S(RadixPorts.Digit _),C ReadR=>Some(equation(v 1)(c(Test true)[v 0;v 2]))
 |S(RadixPorts.Digit a),C(Test b)=>Some(equation(v 1)(c(Take b a)[v 0;v 2]))
 |S(RadixPorts.Digit b),C(Take u a)=>Some(equation(v 1)(c(Test(u&&Bool.eqb a b))[v 0;v 2]))
 |S RadixPorts.EndKey,C(Test b)=>Some(equation(v 0)(c(Final b)[v 1]))
 |S RadixPorts.EndKey,C(Final b)=>Some(equation(c(Answer b)[])(v 0))
 |C(Answer b),C First=>Some(equation(v 0)(c(Second b)[v 1]))
 |C(Answer b),C(Second a)=>Some(equation(c(Answer(a&&b))[])(v 0))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 positive p && negb(positive n) && conserved(free_names g)(seq 0(arity p+arity n)) &&
 bound_ok g && graph_arity arity g && (size g<=?7) end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as [p|p],n as [n|n];destruct p,n;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 7.
Proof. intros p n rhs T;pose proof(all_rows p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.

Definition lit:=literal symbol.
Fixpoint word (w:bytes):lit:=match w with []=>Atom(S RadixPorts.EndKey)[]|b::tl=>Atom(S(RadixPorts.Digit b))[word tl]end.
Definition row w:=Atom(S RadixPorts.Single)[word [];word w].
Definition br l r:=Atom(S RadixPorts.Branch)[l;r].
Fixpoint bank(t:rope comparison):lit:=match t with
 |Leaf e=>br(row(fst(words e)))(row(snd(words e)))|Fork l r=>br(bank l)(bank r)end.
Definition sides t:=match t with Leaf e=>(row(fst(words e)),row(snd(words e)))|Fork l r=>(bank l,bank r)end.
Definition look q:lit:=match q with Check t=>bank t|Inspect t=>fst(sides t)|LeftEnd _|RightEnd _|Stop _=>word[]
 |RightRow e=>row(snd(words e))|HeaderL e=>word(fst(words e))|HeaderR e=>word(snd(words e))
 |Compare _ xs=>word(map fst xs)|Other _ _ b xs=>word(b::map snd xs) end.
Definition op(q:request):agent_form symbol:=match q with Check _=>Form(C Begin)[]|Inspect t=>Form(C See)[snd(sides t)]
 |LeftEnd e=>Form(C DropL)[word(fst(words e));row(snd(words e))]
 |RightRow e=>Form(C PeekR)[word(fst(words e))]
 |RightEnd e=>Form(C DropR)[word(snd(words e));word(fst(words e))]
 |HeaderL e=>Form(C ReadL)[word(snd(words e))]|HeaderR e=>Form(C ReadR)[word(map fst(fields e))]
 |Compare u xs=>Form(C(Test u))[word(map snd xs)]
 |Other u a b xs=>Form(C(Take u a))[word(map fst xs)]|Stop u=>Form(C(Final u))[]end.
Definition result b:=Atom(C(Answer b))[].
Definition first(_:unit):=Form(C First)[].
Definition second(_:unit)b:=Form(C(Second b))[].
Definition drawing {A:Set}:=@draw request unit bool symbol look op result first second A.
Lemma raised {A:Set}x:raise(@material symbol A x)=material x. Proof. apply sub_material. Qed.
Lemma entered {A:Set} q(o:term symbol A):let '(u,w):=advance act q in stage positive table(drawing(Job q)o)w(drawing u o).
Proof. destruct q as [[e|l r]|[e|l r]|e|e|e|[hl hr fs]|[hl hr fs]|u [|[a b]xs]|u a b xs|u];apply edge;try reflexivity.
 destruct l as [e|l1 l2];cbn [drawing draw look op act advance bank sides fst snd br material encounter positive RadixPorts.positive table parallel fork c agent
 first kind stored map List.app load nth option_map sub_graph sub_term RAMPortGraph.up];rewrite ?raised;reflexivity.
Qed.
Print Assumptions entered.
