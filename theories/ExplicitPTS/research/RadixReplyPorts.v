From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixScan RadixReplyTraversal RadixReplyMachine.
From PTSrk.ExplicitPTS.research Require RadixScatterPairPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Inductive control:Set:=
| Store(w ok bit:bool) | BranchCell (last:tag) | Live (last:tag)
| Open | SkipKey | ReadTag | Walk (d:direction) | Pop(w ok:bool)
| First | Second(last:tag)
| Op(p:field) | End | Next | Loop | NextDown(p:field)
| Clean | DropInput | DropAcc | Collected(full:bool) | PFirst | PSecond(full:bool) | ToSort.
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Cmd(s:control)|Pair(s:RadixScatterPairPorts.cmd).
Definition pair_symbol s:=match s with RadixScatterPairPorts.Sort a=>Sort a|RadixScatterPairPorts.Cmd a=>Pair a end.
Definition positive s:=match s with Sort a=>RadixPorts.positive a
| Pair a=>RadixScatterPairPorts.positive(RadixScatterPairPorts.Cmd a)
| Cmd(Store _ _ _)|Cmd(BranchCell _)|Cmd(Live _)|Cmd(Op _)|Cmd End|Cmd(Collected _)=>true
| _=>false end.
Definition aux s:=match s with Sort a=>RadixPorts.aux a
| Pair a=>RadixScatterPairPorts.aux(RadixScatterPairPorts.Cmd a)
| Cmd(Store _ _ _)|Cmd(BranchCell _)|Cmd SkipKey|Cmd(Pop _ _)|Cmd First|Cmd(Second _)
| Cmd Next|Cmd Loop|Cmd(NextDown _)|Cmd DropInput|Cmd PFirst | Cmd (PSecond true)| Cmd ToSort=>2
| Cmd End|Cmd (Collected false)=>0 | _=>1 end.

Definition returned {A:Set} s (x o:term symbol A):=equation(node(Cmd(Live s))[x])o.
Definition part {A:Set} (x:option(term symbol A))(o:term symbol A):=
 match x with Some u=>equation(node(Cmd(Collected true))[u])o | None=>equation(node(Cmd(Collected false))[])o end.
Definition nilword {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition bitcell {A:Set}(b:bool)(tl:term symbol A):=node(Sort(RadixPorts.Digit b))[tl].
Definition stored {A:Set} w ok b (xs ys:term symbol A):=node(Cmd(Store w ok b))[xs;ys].
Definition launch_fork (l r join:control):graph symbol nat:=fresh(beside
 (equation(var(Some 0))(node(Cmd l)[node(Cmd join)[var None;var(Some 2)]]))
 (equation(var(Some 1))(node(Cmd r)[var None]))).
Definition pop_result {A:Set} (w ok b:bool)(tl acc o:term symbol A):=
 returned (if w then Some b else None) (stored w ok b tl acc) o.
Definition down_result {A:Set} (p:field)(v:tag)(w ok prior:bool)(xs acc o:term symbol A):=
 if w then returned None (stored true ok prior xs acc) o else
 match p with
 |Address=>returned None (stored false (ok && match v with Some b=>Bool.eqb prior b|None=>false end) false xs acc) o
 |Datum=>returned None (stored false ok false xs (bitcell (ok && match v with Some b=>b|None=>false end) acc)) o end.
Definition table (p n:symbol):option(graph symbol nat):=
 let v:=@var symbol nat in match p,n with
 |Sort a,Sort b=>option_map(place Sort)(RadixPorts.table a b)
 |Sort a,Pair b=>option_map(place pair_symbol)(RadixScatterPairPorts.table(RadixScatterPairPorts.Sort a)(RadixScatterPairPorts.Cmd b))
 |Pair a,Sort b=>option_map(place pair_symbol)(RadixScatterPairPorts.table(RadixScatterPairPorts.Cmd a)(RadixScatterPairPorts.Sort b))
 |Pair a,Pair b=>option_map(place pair_symbol)(RadixScatterPairPorts.table(RadixScatterPairPorts.Cmd a)(RadixScatterPairPorts.Cmd b))
 |Sort RadixPorts.EmptyTree,Cmd Open=>Some(part None (v 0))
 |Cmd(Collected false),Cmd Next=>Some(equation(v 0)(node(Cmd DropAcc)[v 1]))
 |Cmd(Op _),Cmd DropAcc=>Some(equation(v 0)(node(Cmd DropAcc)[v 1]))
 |Cmd End,Cmd DropAcc=>Some(part None (v 0))
 |Sort RadixPorts.Branch,Cmd Open=>Some(launch_fork Open Open First)
 |Sort RadixPorts.Single,Cmd Open=>Some(equation(v 0)(node(Cmd SkipKey)[v 1;v 2]))
 |Sort RadixPorts.EndKey,Cmd SkipKey=>Some(equation(v 0)(node(Cmd ReadTag)[v 1]))
 |Sort(RadixPorts.Digit b),Cmd ReadTag=>Some(returned None (stored b true false (v 0) nilword) (v 1))
 |Cmd(BranchCell s),Cmd(Walk d)=>Some(launch_fork (Walk d)(Walk(right d s)) First)
 |Cmd(Store w ok b),Cmd(Walk(Up p))=>
   if match p with Address=>true|Datum=>w end
   then Some(equation(v 0)(node(Cmd(Pop w ok))[v 1;v 2]))
   else Some(returned (if w then Some b else None) (stored w ok b (v 0)(v 1)) (v 2))
 |Cmd(Store w ok b),Cmd(Walk(Down p c))=>Some(down_result p c w ok b (v 0)(v 1)(v 2))
 |Sort RadixPorts.EndKey,Cmd(Pop w ok)=>Some(pop_result w ok false nilword (v 0)(v 1))
 |Sort(RadixPorts.Digit b),Cmd(Pop w ok)=>Some(pop_result w ok b (v 0)(v 1)(v 2))
 |Cmd(Live s),Cmd First=>Some(equation(v 1)(node(Cmd(Second s))[v 0;v 2]))
 |Cmd(Live b),Cmd(Second a)=>Some(returned (newer a b) (node(Cmd(BranchCell a))[v 1;v 0]) (v 2))
 |Cmd(Live _),Cmd Next=>Some(equation(v 1)(node(Cmd Loop)[v 0;v 2]))
 |Cmd(Op p),Cmd Loop=>Some(equation(v 1)(node(Cmd(Walk(Up p)))[node(Cmd(NextDown p))[v 0;v 2]]))
 |Cmd(Live _),Cmd(NextDown p)=>Some(equation(v 0)(node(Cmd(Walk(Down p None)))[node(Cmd Next)[v 1;v 2]]))
 |Cmd End,Cmd Loop=>Some(equation(v 0)(node(Cmd Clean)[v 1]))
 |Cmd(BranchCell _),Cmd Clean=>Some(launch_fork Clean Clean PFirst)
 |Cmd(Store true _ _),Cmd Clean=>Some(equation(v 0)(node(Cmd DropInput)[v 1;v 2]))
 |Cmd(Store false ok _),Cmd Clean=>Some(part (Some(node(Sort RadixPorts.Single)[v 0;bitcell ok(v 1)])) (v 2))
 |Sort(RadixPorts.Digit _),Cmd DropInput=>Some(equation(v 0)(node(Cmd DropInput)[v 1;v 2]))
 |Sort RadixPorts.EndKey,Cmd DropInput=>Some(equation(v 0)(node(Cmd DropAcc)[v 1]))
 |Sort(RadixPorts.Digit _),Cmd DropAcc=>Some(equation(v 0)(node(Cmd DropAcc)[v 1]))
 |Sort RadixPorts.EndKey,Cmd DropAcc=>Some(part None (v 0))
 |Cmd(Collected true),Cmd PFirst=>Some(equation(v 1)(node(Cmd(PSecond true))[v 0;v 2]))
 |Cmd(Collected false),Cmd PFirst=>Some(equation(v 0)(node(Cmd(PSecond false))[v 1]))
 |Cmd(Collected true),Cmd(PSecond true)=>Some(part (Some(node(Sort RadixPorts.Branch)[v 1;v 0])) (v 2))
 |Cmd(Collected true),Cmd(PSecond false)|Cmd(Collected false),Cmd(PSecond true)=>Some(part (Some(v 0)) (v 1))
 |Cmd(Collected false),Cmd(PSecond false)=>Some(part None (v 0))
 |Cmd(Collected true),Cmd ToSort=>Some(equation(v 1)(node(Sort RadixPorts.Iterate)[v 0;v 2]))
 |Cmd(Collected false),Cmd ToSort=>Some(equation(v 0)(node(Sort RadixPorts.Iterate)[node(Sort RadixPorts.EmptyTree)[];v 1]))
 |_,_=>None end.
Definition checked p n :=match table p n with None=>true|Some g=>
 positive p && negb(positive n) && conserved(free_names g)(seq 0(aux p+aux n)) &&
 bound_ok g && graph_arity aux g && (size g<=?4) end.
Lemma all_rules p n : checked p n=true.
Proof.
 destruct p as [p|p|p],n as [n|n|n];destruct p,n;
 repeat match goal with d:direction|-_=>destruct d |p:field|-_=>destruct p
 |v:tag|-_=>destruct v as [[|]|] | b:bool|-_=>destruct b end;reflexivity.
Qed.
Theorem signature : rules_well_formed positive aux table 4.
Proof.
 intros p n rhs T;pose proof(all_rules p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok.
Qed.

Definition lit:=literal symbol.
Fixpoint word (bs:bits):lit:=match bs with []=>Atom(Sort RadixPorts.EndKey)[]
 |b::tl=>Atom(Sort(RadixPorts.Digit b))[word tl] end.
Fixpoint rawtree(t:rope raw):lit:=match t with
|Leaf(w,bs)=>Atom(Sort RadixPorts.Single)[word [];word(w::bs)]
|RadixPartition.Fork l r=>Atom(Sort RadixPorts.Branch)[rawtree l;rawtree r] end.
Definition cell (x:lane):lit:=Atom(Cmd(Store(writing x)(valid x)(held x)))[word(remaining x);word(answer x)].
Fixpoint bank (t:tree):lit:=match t with Item x=>cell x|Branch s l r=>Atom(Cmd(BranchCell s))[bank l;bank r] end.
Definition target (q:request):lit:=match q with Load t=>rawtree t|Strip _=>word[]
 |RadixReplyMachine.ReadTag(w,bs)=>word(w::bs)|RadixReplyMachine.Walk _ t=>bank t |Take _ x=>word(remaining x) end.
Definition op (q:request):agent_form symbol:=match q with Load _=>Form(Cmd Open)[]
 |Strip(w,bs)=>Form(Cmd SkipKey)[word(w::bs)]
 |RadixReplyMachine.ReadTag _=>Form(Cmd ReadTag)[]
 |RadixReplyMachine.Walk d _=>Form(Cmd(Walk d))[]
 |Take _ x=>Form(Cmd(Pop(writing x)(valid x)))[word(answer x)] end.
Definition response (x:state):lit:=Atom(Cmd(Live(fst x)))[bank(snd x)].
Definition first (_:unit):agent_form symbol:=Form(Cmd First)[].
Definition second (_:unit)(v:state):agent_form symbol:=Form(Cmd(Second(fst v)))[bank(snd v)].
Definition drawing {A:Set}:= @draw request unit state symbol target op response first second A.
Lemma raised_literal {A:Set} x :raise(@material symbol A x)=material x. Proof. apply sub_material. Qed.
Lemma entered {A:Set} q (o:term symbol A):let '(u,w):=advance run q in
 stage positive table (drawing(Job q)o) w (drawing u o).
Proof.
  destruct q as [t|[w bs]|[w bs]|d t|p x].
  - destruct t as [[w bs]|l r];apply edge;try reflexivity.
    cbn [drawing draw target op advance run rawtree material encounter positive table launch_fork agent first
      kind stored map List.app load nth option_map sub_graph sub_term up];rewrite !raised_literal;reflexivity.
  - apply edge;reflexivity.
  - apply edge;reflexivity.
  - destruct t as [[w ok b bs a]|s l r], d as [p|p c].
    + destruct p,w;apply edge;reflexivity.
    + destruct p,w;apply edge;reflexivity.
    + apply edge;cbn [drawing draw target op advance run bank material encounter positive table launch_fork
          agent first kind stored map List.app load nth option_map sub_graph sub_term up];rewrite !raised_literal;reflexivity.
    + apply edge;cbn [drawing draw target op advance run bank material encounter positive table launch_fork
          agent first kind stored map List.app load nth option_map sub_graph sub_term up];rewrite !raised_literal;reflexivity.
  - destruct x as [w ok b [|x bs] a];apply edge;reflexivity.
Qed.
Theorem trace {A:Set} q d w v (o:term symbol A):finishes run join (Job q) d w v ->
 RAMPortTrace.path positive table (drawing(Job q)o) d w (drawing(Returned v)o).
Proof.
 apply RadixReplyTraversal.port_trace.
 - intros;apply entered.
 - intros ? [] [s t];reflexivity.
 - intros ? [] [s t] [u r];reflexivity.
Qed.
Print Assumptions signature.
Print Assumptions trace.
