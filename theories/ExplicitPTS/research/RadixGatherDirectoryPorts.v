From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixRankBits RadixRankPorts RadixInstalledRank 
 RadixReplyTraversal RadixOpenPorts RadixGatherSeed RadixGatherDirectory.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Mark|MFirst|MSecond|Marked|Number|Zip|ForkAt|LeafAt|Seal|Index|Parent|LeftBit(b:bool)
 |RestoreP|RestoreL|DFirst|DSecond|Dirs|Finish|Template|Stitch.
Inductive ext:Set:=QLeaf|QFork|DirLeaf|DirFork|More|Fields.
Inductive symbol:Set:=R(s:RadixRankPorts.symbol)|C(c:cmd)|X(x:ext).
Definition positive s:=match s with R s=>RadixRankPorts.positive s|X _|C Marked|C Dirs|C Template=>true|_=>false end.
Definition aux s:=match s with R s=>RadixRankPorts.arity s|X QLeaf|X QFork|X DirFork=>2|X DirLeaf=>1|X More=>3|X Fields=>5
 |C Mark=>1|C MFirst|C DFirst|C Marked|C Dirs|C Number|C Zip=>2|C MSecond|C DSecond|C ForkAt|C LeafAt| C Finish=>3
 |C Seal|C Template|C Stitch=>4|C Index=>5|C Parent|C(LeftBit _)|C RestoreP|C RestoreL=>6 end.
Definition v:=@var symbol nat.
Definition c {A:Set} s(xs:list(term symbol A)):=node(C s)xs.
Definition x {A:Set} s(xs:list(term symbol A)):=node(X s)xs.
Definition z {A:Set}:term symbol A:=node(R RadixRankPorts.End)[].
Definition bit {A:Set} b(t:term symbol A):=node(R(RadixRankPorts.Bit b))[t].
Definition lane {A:Set} b (k v:term symbol A):=node(R(RadixRankPorts.Lane b))[k;v].
Definition fork {A:Set}(l r:term symbol A):=node(R(RadixRankPorts.Branch false false false))[l;r].
Definition mark_fork:graph symbol nat:=let a:=fun i=>@var symbol(option nat)(Some i)in fresh(beside
 (equation(a 0)(c Mark[c MFirst[var None;a 2]]))(equation(a 1)(c Mark[var None]))).
Definition zip_fork:graph symbol nat:=let a:=fun i=>@var symbol(option nat)(Some i)in fresh(beside
 (equation(a 2)(c Zip[a 0;c DFirst[var None;a 4]]))(equation(a 3)(c Zip[a 1;var None]))).
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |R a,R b=>option_map(place R)(RadixRankPorts.table a b)
 |R(RadixRankPorts.Lane false),C Mark=>Some(equation(c Marked[lane false(v 0)(v 1);lane true z z])(v 2))
 |R(RadixRankPorts.Branch false false false),C Mark=>Some mark_fork
 |C Marked,C MFirst=>Some(equation(v 2)(c MSecond[v 0;v 1;v 3]))
 |C Marked,C MSecond=>Some(equation(c Marked[fork(v 2)(v 0);fork(v 3)(v 1)])(v 4))
 |C Marked,C Number=>Some(equation(v 2)(node(R RadixRankPorts.Loop)[v 1;c Zip[v 0;v 3]]))
 |R(RadixRankPorts.Lane _),C Zip=>Some(equation(v 2)(c LeafAt[v 0;v 1;v 3]))
 |R(RadixRankPorts.Branch _ _ _),C Zip=>Some(equation(v 2)(c ForkAt[v 0;v 1;v 3]))
 |R(RadixRankPorts.Branch false false false),C ForkAt=>Some zip_fork
 |R(RadixRankPorts.Lane false),C LeafAt=>Some(equation(v 3)(c Seal[v 2;v 0;v 1;v 4]))
 |R RadixRankPorts.End,C Seal=>Some(equation(v 0)(c Index[z;z;v 1;v 2;v 3]))
 |R(RadixRankPorts.Bit b),C Index=>Some(equation(v 0)(c Index[bit b(v 1);bit b(v 2);v 3;v 4;v 5]))
 |R RadixRankPorts.End,C Index=>Some(equation(v 2)(c Parent[v 3;z;z;v 0;v 1;v 4]))
 |R(RadixRankPorts.Bit b),C Parent=>Some(equation(v 1)(c(LeftBit b)[v 0;v 2;v 3;v 4;v 5;v 6]))
 |R(RadixRankPorts.Bit a),C(LeftBit b)=>Some(equation(v 1)(c Parent[v 0;bit b(v 2);bit a(v 3);v 4;v 5;v 6]))
 |R RadixRankPorts.End,C Parent=>Some(equation(v 1)(c RestoreP[z;v 2;v 0;v 3;v 4;v 5]))
 |R(RadixRankPorts.Bit b),C RestoreP=>Some(equation(v 0)(c RestoreP[bit b(v 1);v 2;v 3;v 4;v 5;v 6]))
 |R RadixRankPorts.End,C RestoreP=>Some(equation(v 1)(c RestoreL[z;v 0;v 2;v 3;v 4;v 5]))
 |R(RadixRankPorts.Bit b),C RestoreL=>Some(equation(v 0)(c RestoreL[bit b(v 1);v 2;v 3;v 4;v 5;v 6]))
 |R RadixRankPorts.End,C RestoreL=>Some(equation(c Dirs[x QFork[x QLeaf[v 0;bit false(v 3)];x QLeaf[v 2;bit true(v 4)]];x DirLeaf[v 1]])(v 5))
 |C Dirs,C DFirst=>Some(equation(v 2)(c DSecond[v 0;v 1;v 3]))
 |C Dirs,C DSecond=>Some(equation(c Dirs[x QFork[v 2;v 0];x DirFork[v 3;v 1]])(v 4))
 |C Dirs,C Finish=>Some(equation(v 2)(c Stitch[v 0;v 1;v 3;v 4]))
 |C Template,C Stitch=>Some(equation(x More[v 4;x Fields[v 0;v 5;v 1;v 2;v 3];v 6])(v 7))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 positive p && negb(positive n) && conserved(free_names g)(seq 0(aux p+aux n)) &&
 bound_ok g && graph_arity aux g && (size g<=?7) end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as [p|p|p],n as [n|n|n];destruct p,n;
 repeat match goal with m:RadixRankPorts.mode|-_=>destruct m|k:RadixRankPorts.frame|-_=>destruct k|b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive aux table 7.
Proof.
 intros p n rhs T;pose proof(all_rows p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok.
Qed.

Definition lit:=literal symbol.
Fixpoint word (w:bytes):lit:=match w with []=>Atom(R RadixRankPorts.End)[]|b::tl=>Atom(R(RadixRankPorts.Bit b))[word tl]end.
Fixpoint raw (t:rope descriptor):lit:=match t with Leaf e=>Atom(R(RadixRankPorts.Lane false))[word(parent e);word(left_addr e++right_addr e)]
 |Fork l r=>Atom(R(RadixRankPorts.Branch false false false))[raw l;raw r]end.
Fixpoint rankbank(t:RadixRankBits.bank bytes):lit:=match t with
 |RadixRankBits.lane b bs v=>Atom(R(RadixRankPorts.Lane b))[word bs;word v]
 |branch c o a l r=>Atom(R(RadixRankPorts.Branch c o a))[rankbank l;rankbank r]end.
Fixpoint asks(t:qr):lit:=match t with Leaf(a,h)=>Atom(X QLeaf)[word a;word h]|Fork l r=>Atom(X QFork)[asks l;asks r]end.
Fixpoint sites(t:rope bytes):lit:=match t with Leaf a=>Atom(X DirLeaf)[word a]|Fork l r=>Atom(X DirFork)[sites l;sites r]end.
Definition marked t:=Atom(C Marked)[raw t;rankbank(tagged t)].
Definition mh (_:rope descriptor):=Form(C Mark)[].
Definition mf(_:unit):=Form(C MFirst)[].
Definition ms(_:unit)t:=Form(C MSecond)[raw t;rankbank(tagged t)].
Definition mdraw {A:Set}:=@draw (rope descriptor) unit (rope descriptor) symbol raw mh marked mf ms A.
Lemma raised {A:Set}x:raise(@material symbol A x)=material x. Proof. apply sub_material. Qed.
Lemma mentered {A:Set} t(o:term symbol A):let '(u,w):=advance shape t in
 stage positive table(mdraw(Job t)o)w(mdraw u o).
Proof. destruct t;apply edge;[reflexivity|]. cbn [mdraw draw raw mh advance shape material encounter positive
 RadixRankPorts.positive table mark_fork c agent mf kind stored map List.app load nth option_map sub_graph sub_term RAMPortGraph.up];rewrite !raised;reflexivity. Qed.

Definition df(_:unit):=Form(C DFirst)[].
Definition ds(_:unit)b:=Form(C DSecond)[asks(fst b);sites(snd b)].
Definition obtained b:=Atom(C Dirs)[asks(fst b);sites(snd b)].
Definition look(q:request):lit:=match q with
 |RadixGatherDirectory.Zip t _=>rankbank(erase t)|Inspect t _=>raw(original t)
 |Word (RadixGatherDirectory.Seal _ _) _=>word[]
 |Word (RadixGatherDirectory.Index bs _ _ _ _) _=>word bs
 |Word (RadixGatherDirectory.Parent p _ _ _ _ _ _) _=>word p
 |Word (RadixGatherDirectory.LeftBit _ _ l r _ _ _ _) _=>word(l++r)
 |Word (RadixGatherDirectory.RestoreP xs _ _ _ _ _) _ |Word (RadixGatherDirectory.RestoreL xs _ _ _ _ _) _=>word xs end.
Definition op(q:request):agent_form symbol:=match q with
 |RadixGatherDirectory.Zip t _=>Form(C Zip)[raw(original t)]
 |Inspect (RadixRankBits.lane _ bs _) _=>Form(C LeafAt)[word bs;word []]
 |Inspect (branch _ _ _ l r) _=>Form(C ForkAt)[rankbank(erase l);rankbank(erase r)]
 |Word (RadixGatherDirectory.Seal bs e) _=>Form(C Seal)[word bs;word(parent e);word(left_addr e++right_addr e)]
 |Word (RadixGatherDirectory.Index _ hi hj p lr) _=>Form(C Index)[word hi;word hj;word p;word lr]
 |Word (RadixGatherDirectory.Parent _ l r rp rl hi hj) _=>Form(C Parent)[word(l++r);word rp;word rl;word hi;word hj]
 |Word (RadixGatherDirectory.LeftBit b p _ _ rp rl hi hj) _=>Form(C(LeftBit b))[word p;word rp;word rl;word hi;word hj]
 |Word (RadixGatherDirectory.RestoreP _ p rl r hi hj) _=>Form(C RestoreP)[word p;word rl;word r;word hi;word hj]
 |Word (RadixGatherDirectory.RestoreL _ l p r hi hj) _=>Form(C RestoreL)[word l;word p;word r;word hi;word hj] end.
Definition drawing {A:Set}:=@draw request unit dirs symbol look op obtained df ds A.
Lemma entered {A:Set} q(o:term symbol A):let '(u,w):=advance act q in stage positive table(drawing(Job q)o)w(drawing u o).
Proof.
 destruct q as [[b bs d|carry_ off a l r] V|[b bs d|carry_ off a l r]V|s V].
 - destruct b;apply edge;reflexivity.
 - destruct carry_,off,a;apply edge;reflexivity.
 - apply edge;reflexivity.
 - apply edge;cbn [drawing draw look op advance act rankbank raw original material encounter positive RadixRankPorts.positive
   table zip_fork c agent df kind stored map List.app load nth option_map sub_graph sub_term RAMPortGraph.up];rewrite !raised;reflexivity.
 - destruct s as [be d|[|b be]i j p lr|[|b p] l r rp rl i j|b p [|a l] r rp rl i j|[|b bs]p rl r i j|[|b bs]l p r i j];
    try (apply edge;reflexivity).
   + apply edge;cbn [drawing draw act scalar_action advance_word advance next look op word material encounter positive
     RadixRankPorts.positive table c agent kind stored map List.app load nth option_map sub_graph sub_term];rewrite firstn_skipn;reflexivity.
   + cbn [good length]in V;destruct l;[apply edge;reflexivity|discriminate].
   + cbn [good length]in V;discriminate.
Qed.
Print Assumptions signature.
