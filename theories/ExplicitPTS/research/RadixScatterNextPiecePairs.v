From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixSortedRead
 RadixScatter RadixScatterPair RadixReplyTraversal RadixGatherDirectory.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition result:=rope(cursor bytes).
Definition subs(t:rope descriptor):=rmap(fun r=>(left_addr r,right_addr r))t.
Inductive request:Set:=Start(t:rope descriptor)|Select(t:rope descriptor)|Right(x:descriptor)|ClearRight(x:descriptor)
 |Left(x:descriptor)|ClearLeft(x:descriptor)|Reverse(xs rev right parent:bytes)|Pour(rev right parent:bytes).
Definition join(_:unit):result->result->result:=@Fork(cursor bytes).
Definition act q:action request unit result:=match q with
 |Start t=>Again(Select t)|Select(Leaf x)=>Again(Right x)|Select(Fork l r)=>ForkJobs tt(Start l)(Start r)
 |Right x=>Again(ClearRight x)|ClearRight x=>Again(Left x)|Left x=>Again(ClearLeft x)
 |ClearLeft x=>Again(Reverse(left_addr x)[](right_addr x)(parent x))
 |Reverse [] acc r p=>Again(Pour acc r p)|Reverse(b::tl)acc r p=>Again(Reverse tl(b::acc) r p)
 |Pour [] r p=>Emit(Leaf(p,r))|Pour(b::tl)r p=>Again(Pour tl(b::r)p)end.
Lemma pouring xs r p:finishes act join(Job(Pour xs r p))(S(length xs))(S(length xs))(Leaf(p,rev xs++r)).
Proof. revert r;induction xs;intro;[apply emit_run;reflexivity|]. cbn [length rev];rewrite <-app_assoc;eapply again_run;[reflexivity|apply IHxs]. Qed.
Lemma reversing xs acc r p:let n:=2*length xs+length acc+2 in
 finishes act join(Job(Reverse xs acc r p))n n(Leaf(p,rev acc++xs++r)).
Proof. revert acc;induction xs as [|b xs IH];intro acc.
 - cbn [length List.app Nat.mul Nat.add];replace (length acc+2)with(S(S(length acc)))by lia;eapply again_run;[reflexivity|apply pouring].
 - specialize(IH(b::acc));cbn [rev length]in IH;rewrite <-app_assoc in IH;
 replace(2*length(b::xs)+length acc+2)with(S(2*length xs+S(length acc)+2))by(cbn[length];lia).
 eapply again_run;[reflexivity|exact IH].
Qed.
Theorem execute f t:Forall(fun x=>length(left_addr x)<=f)(seq_of t)->exists d w,
 finishes act join(Job(Start t))d w(source_graph t)/\d<=4*height t+2*f+8 /\w+4<=(2*f+12)*leaves t.
Proof. induction t as [x|l L r R];intro H.
 - inversion H as [|? ? Fit _]. pose proof(reversing(left_addr x)[](right_addr x)(parent x))as Z.
   do 2 eexists;split;[do 6(eapply again_run;[reflexivity|]);exact Z|cbn [height leaves length];lia].
 - apply Forall_app in H as [X Y];destruct(L X)as [d [v [Go [D V]]]],(R Y)as [e [u [Go' [E U]]]].
   destruct(@fork_run _ _ _ act join(Select(Fork l r)) _ _ _ _ _ _ _ _ _ eq_refl Go Go')as [k [Run B]].
   do 2 eexists;split;[eapply again_run;[reflexivity|exact Run]|cbn [height leaves];rewrite Nat.mul_add_distr_l;lia].
Qed.
Inductive cmd:Set:=Slot|Forks|Done|Begin|Inspect|GetRight|EndRight|GetLeft|EndLeft|Flip|Prepend|First|Second.
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Cmd(c:cmd).
Definition positive s:=match s with Sort a=>RadixPorts.positive a|Cmd Slot|Cmd Forks|Cmd Done=>true|_=>false end.
Definition arity s:=match s with Sort a=>RadixPorts.aux a|Cmd Slot|Cmd Done=>1|Cmd Forks|Cmd Begin|Cmd First|Cmd Second=>2
 |Cmd Inspect|Cmd GetRight|Cmd GetLeft|Cmd Prepend=>3|_=>4 end.
Definition v:=@var symbol nat.
Definition bus {A:Set}s(args:list(term symbol A)):=node(Cmd s)args.
Definition digit {A:Set}b(t:term symbol A):=node(Sort(RadixPorts.Digit b))[t].
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition fork {A:Set}(l r:term symbol A):=node(Sort RadixPorts.Branch)[l;r].
Definition single {A:Set}(k value:term symbol A):=node(Sort RadixPorts.Single)[k;value].
Definition spawn:graph symbol nat:=let a:=fun i=>@var symbol(option nat)(Some i)in
 fresh(beside(equation(a 2)(bus Begin[a 0;bus First[var None;a 4]]))(equation(a 3)(bus Begin[a 1;var None]))).
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Sort a,Sort b=>option_map(place Sort)(RadixPorts.table a b)
 |Sort RadixPorts.Branch,Cmd Begin=>Some(equation(v 2)(bus Inspect[v 0;v 1;v 3]))
 |Cmd Forks,Cmd Inspect=>Some spawn
 |Cmd Slot,Cmd Inspect=>Some(equation(v 2)(bus GetRight[v 1;v 0;v 3]))
 |Sort RadixPorts.Single,Cmd GetRight=>Some(equation(v 0)(bus EndRight[v 2;v 1;v 3;v 4]))
 |Sort RadixPorts.EndKey,Cmd EndRight=>Some(equation(v 0)(bus GetLeft[v 1;v 2;v 3]))
 |Sort RadixPorts.Single,Cmd GetLeft=>Some(equation(v 0)(bus EndLeft[v 1;v 2;v 3;v 4]))
 |Sort RadixPorts.EndKey,Cmd EndLeft=>Some(equation(v 0)(bus Flip[z;v 1;v 2;v 3]))
 |Sort(RadixPorts.Digit b),Cmd Flip=>Some(equation(v 0)(bus Flip[digit b(v 1);v 2;v 3;v 4]))
 |Sort RadixPorts.EndKey,Cmd Flip=>Some(equation(v 0)(bus Prepend[v 1;v 2;v 3]))
 |Sort(RadixPorts.Digit b),Cmd Prepend=>Some(equation(v 0)(bus Prepend[digit b(v 1);v 2;v 3]))
 |Sort RadixPorts.EndKey,Cmd Prepend=>Some(equation(bus Done[single(v 1)(v 0)])(v 2))
 |Cmd Done,Cmd First=>Some(equation(v 1)(bus Second[v 0;v 2]))
 |Cmd Done,Cmd Second=>Some(equation(bus Done[fork(v 1)(v 0)])(v 2))|_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>positive p && negb(positive n) &&
 conserved(free_names g)(seq 0(arity p+arity n)) && bound_ok g && graph_arity arity g && (size g<=?4) end.
Lemma all_rules p n:checked p n=true.
Proof. destruct p as [p|p],n as [n|n];destruct p,n;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 4.
Proof. intros p n rhs T;pose proof(all_rules p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition lit:=literal symbol.
Fixpoint word(bs:bytes):lit:=match bs with []=>Atom(Sort RadixPorts.EndKey)[]|b::tl=>Atom(Sort(RadixPorts.Digit b))[word tl]end.
Definition child bs:=Atom(Sort RadixPorts.Single)[word [];word bs].
Fixpoint raw(t:rope descriptor):lit:=match t with Leaf x=>Atom(Sort RadixPorts.Branch)[child(left_addr x);child(right_addr x)]
 |Fork l r=>Atom(Sort RadixPorts.Branch)[raw l;raw r]end.
Fixpoint directory (t:rope bytes):lit:=match t with Leaf p=>Atom(Cmd Slot)[word p]|Fork l r=>Atom(Cmd Forks)[directory l;directory r]end.
Fixpoint packed (t:result):lit:=match t with Leaf(k,v)=>Atom(Sort RadixPorts.Single)[word k;word v]
 |Fork l r=>Atom(Sort RadixPorts.Branch)[packed l;packed r]end.
Definition look q:=match q with Start t=>raw t|Select t=>directory(rmap parent t)|Right x=>child(right_addr x)|ClearRight _|ClearLeft _=>word []
 |Left x=>child(left_addr x)|Reverse xs _ _ _|Pour xs _ _=>word xs end.
Definition handle q:=match q with Start t=>Form(Cmd Begin)[directory(rmap parent t)]
 |Select(Leaf x)=>Form(Cmd Inspect)[child(left_addr x);child(right_addr x)]|Select(Fork l r)=>Form(Cmd Inspect)[raw l;raw r]
 |Right x=>Form(Cmd GetRight)[child(left_addr x);word(parent x)]
 |ClearRight x=>Form(Cmd EndRight)[child(left_addr x);word(right_addr x);word(parent x)]
 |Left x=>Form(Cmd GetLeft)[word(right_addr x);word(parent x)]
 |ClearLeft x=>Form(Cmd EndLeft)[word(left_addr x);word(right_addr x);word(parent x)]
 |Reverse _ a r p=>Form(Cmd Flip)[word a;word r;word p]|Pour _ r p=>Form(Cmd Prepend)[word r;word p]end.
Definition reply t:=Atom(Cmd Done)[packed t].
Definition first(_:unit):=Form(Cmd First)[].
Definition second(_:unit)t:=Form(Cmd Second)[packed t].
Definition drawing {A:Set}:=@draw request unit result symbol look handle reply first second A.
Lemma raised_lit {A:Set}x:raise(@material symbol A x)=material x. Proof. apply sub_material. Qed.
Lemma entered {A:Set} q(o:term symbol A):let '(u,w):=advance act q in stage positive table(drawing(Job q)o)w(drawing u o).
Proof. destruct q as [t|t|x|x|x|x|[|b xs] a r p|[|b xs] r p];try(apply edge;reflexivity).
 - destruct t;apply edge;reflexivity.
 - destruct t;apply edge;[reflexivity|]. cbn [advance act drawing draw look handle directory rmap raw material encounter positive table spawn bus agent first kind stored map List.app load nth option_map sub_graph sub_term RAMPortGraph.up];rewrite !raised_lit;reflexivity.
Qed.
Theorem port_run {A:Set} q d w b (o:term symbol A):finishes act join(Job q)d w b ->
 RAMPortTrace.path positive table (drawing(Job q)o)d w(drawing(Returned b)o).
Proof. apply RadixReplyTraversal.port_trace;[intros;apply entered|intros ? [] x;reflexivity|intros ? [] l r;reflexivity]. Qed.
Print Assumptions port_run.
Print Assumptions signature.
