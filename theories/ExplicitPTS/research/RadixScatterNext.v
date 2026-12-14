From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Arith.Wf_nat Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixReplyTraversal RadixRankBits RadixRankPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition rows:=rope(cursor bytes).
Definition bundle:=(rows*option rows)%type.
Definition join(_:unit)(l r:bundle):bundle:=(Fork(fst l)(fst r),append(snd l)(snd r)).
Definition optional {A B} (f:A->B)(x:option A) :=match x with None=>[]|Some v=>[f v] end.
Definition has {A}(x:option A):bool:=if x then true else false.
Definition archive:=(bytes*bytes)%type.
Definition add_site (s:bytes)(x:archive):archive:=(s++fst x,snd x).
Definition finish (k d:bytes)(a:option archive):bundle:=
 (Leaf(negb(has a)::k,has a::false::d),option_map (@Leaf _) a).
Definition single_write (s be:bytes):bundle:=finish s (s++be) (Some(s,rev be)).
Definition single_query (q:bytes*bytes):bundle:=finish (fst q)(fst q++snd q) None.
Definition query_bank:=rope(bytes*bytes).

Inductive scalar:Set:=
 | RankCopy (src tmp arch site:bytes)
 | RankBack (tmp be arch site:bytes)
 | AddrFlip (src tmp tail:bytes)(rank:option bytes)
 | AddrCopy (src key tail:bytes)(arch:option archive).
Definition digest q:bundle:=match q with
 |RankCopy xs t a s=>finish s (s++rev(rev xs++t)) (Some(s,rev xs++a))
 |RankBack xs b a s=>finish s (s++(rev xs++b)) (Some(s,a))
 |AddrFlip xs t d a=>let s:=rev(rev xs++t) in finish s (s++d)(option_map(fun r=>(s,r))a)
 |AddrCopy xs k d a=>finish (rev xs++k)(rev xs++d)(option_map(add_site(rev xs))a)
 end.
Definition fuel q:=match q with
 |RankCopy xs t _ s=>2*length xs+length t+2*length s+4
 |RankBack xs _ _ s=>length xs+2*length s+3
 |AddrFlip xs t _ _=>2*length xs+length t+2
 |AddrCopy xs _ _ _=>length xs+1 end.
Definition small(q:scalar):scalar+bundle:=match q with
 |RankCopy (b::bs) t a s=>inl(RankCopy bs (b::t)(b::a)s)
 |RankCopy [] t a s=>inl(RankBack t [] a s)
 |RankBack(b::bs)t a s=>inl(RankBack bs(b::t)a s)
 |RankBack [] t a s=>inl(AddrFlip s [] t(Some a))
 |AddrFlip(b::bs)t d a=>inl(AddrFlip bs(b::t)d a)
 |AddrFlip [] t d a=>inl(AddrCopy t [] d (option_map(fun r=>([],r))a))
 |AddrCopy(b::bs)k d a=>inl(AddrCopy bs (b::k)(b::d)(option_map(fun x=>(b::fst x,snd x))a))
 |AddrCopy [] k d a=>inr(finish k d a) end.
Lemma semantic q:match small q with inl r=>fuel q=S(fuel r) /\ digest q=digest r
 |inr x=>fuel q=1 /\ digest q=x end.
Proof.
 destruct q as [[|b xs] t a s|[|b xs] t a s|[|b xs] t d [a|]|[|b xs] k d [[s a]|]];
 cbn [small digest fuel rev length option_map add_site fst snd List.app];
 rewrite ?rev_involutive,?app_nil_r,<-?app_assoc;split;try lia;try reflexivity.
 all:unfold add_site;cbn [fst snd];rewrite ?rev_involutive,?app_nil_r,<-?app_assoc;reflexivity.

Qed.
Inductive req:Type:=Both(t:RadixRankBits.bank bytes)(q:query_bank)|Writes(t:RadixRankBits.bank bytes)
 |Asks(t:query_bank)|Scalar(s:scalar).
Definition act(q:req):action req unit bundle:=match q with
 |Both t q=>ForkJobs tt(Writes t)(Asks q)
 |Writes(lane _ bs s)=>Again(Scalar(RankCopy bs [] [] s))
 |Writes(branch _ _ _ l r)=>ForkJobs tt(Writes l)(Writes r)
 |Asks(Leaf(s,h))=>Again(Scalar(AddrFlip s [] h None))
 |Asks(Fork l r)=>ForkJobs tt(Asks l)(Asks r)
 |Scalar s=>match small s with inl r=>Again(Scalar r)|inr z=>Emit z end end.
Lemma scalar_exec s:finishes act join (Job(Scalar s))(fuel s)(fuel s)(digest s).
Proof.
 remember (fuel s)as n eqn:E;revert s E;induction n as [n IH]using lt_wf_ind;intros s E.
 pose proof (semantic s) as H;destruct(small s)as [r|z]eqn:R;destruct H as [F G];rewrite G.
 - rewrite E,F;eapply again_run;[cbn [act];now rewrite R|];apply IH;lia.
 - rewrite E,F;apply emit_run;cbn [act];now rewrite R.
Qed.
Fixpoint write_bundle(t:RadixRankBits.bank bytes):bundle:=match t with
 |lane _ bs s=>single_write s bs|branch _ _ _ l r=>join tt(write_bundle l)(write_bundle r)end.
Fixpoint ask_bundle(t:query_bank):bundle:=match t with
 |Leaf q=>single_query q|Fork l r=>join tt(ask_bundle l)(ask_bundle r)end.
Fixpoint address_width(t:RadixRankBits.bank bytes)(aw:nat):Prop:=match t with
 |lane _ _ s=>length s=aw|branch _ _ _ l r=>address_width l aw /\ address_width r aw end.
Theorem write_exec t aw vw:address_width t aw->RadixRankBits.width t vw->exists d w,
 finishes act join (Job(Writes t))d w (write_bundle t) /\
 d<=3*RadixRankPorts.height t+2*vw+2*aw+5 /\ w+3<=(2*vw+2*aw+8)*RadixRankPorts.leaves t.
Proof.
 induction t as [b bs s|c o a l L r R];intros A V.
 - pose proof (scalar_exec(RankCopy bs [] [] s))as P;cbn [digest fuel length] in P;rewrite !app_nil_r,rev_involutive in P.
   do 2 eexists;split;[eapply again_run;[reflexivity|exact P]|].
   cbn [RadixRankBits.width address_width RadixRankPorts.height RadixRankPorts.leaves] in *;lia.
 - destruct A as [AL AR],V as [VL VR].
   destruct(L AL VL)as [dl [wl [GL [D W]]]],(R AR VR)as [dr [wr [GR [E N]]]].
   destruct(@fork_run _ _ _ act join(Writes(branch c o a l r)) _ _ _ _ _ _ _ _ _ eq_refl GL GR)as [d [G H]].
   do 2 eexists;split;[exact G|];cbn [RadixRankPorts.leaves RadixRankPorts.height];rewrite Nat.mul_add_distr_l;lia.
Qed.
Theorem ask_exec t aw:Forall(fun q:bytes*bytes=>length(fst q)=aw)(seq_of t)->exists d w,
 finishes act join (Job(Asks t))d w (ask_bundle t) /\
 d<=3*RadixPartition.height t+2*aw+3 /\ w+3<=(2*aw+6)*RadixPartition.leaves t.
Proof.
 induction t as [[s h]|l L r R];intro A.
 - inversion A as [|? ? Width _];cbn [fst] in Width.
   pose proof (scalar_exec(AddrFlip s [] h None))as P;cbn [digest fuel length option_map] in P;rewrite app_nil_r,rev_involutive in P.
   do 2 eexists;split;[eapply again_run;[reflexivity|exact P]|];cbn [RadixPartition.height RadixPartition.leaves];lia.
 - apply Forall_app in A as [AL AR].
   destruct(L AL)as [dl [wl [GL [D W]]]],(R AR)as [dr [wr [GR [E N]]]].
   destruct(@fork_run _ _ _ act join(Asks(Fork l r)) _ _ _ _ _ _ _ _ _ eq_refl GL GR)as [d [G H]].
   do 2 eexists;split;[exact G|];cbn [RadixPartition.leaves RadixPartition.height];rewrite Nat.mul_add_distr_l;lia.
Qed.

Inductive cmd:Set:= QLeaf|QFork|Out(arch:bool)|Build|Collect|Query|First|Second(arch:bool)|Release|ReleaseSaved
 |RCopy|RBack|Flip(arch:bool)|Put(arch:bool).
Inductive symbol:Set:=Rank(s:RadixRankPorts.symbol)|Sort(s:RadixPorts.symbol)|Cmd(s:cmd).
Definition positive s:=match s with Rank a=>RadixRankPorts.positive a|Sort a=>RadixPorts.positive a
 |Cmd QLeaf|Cmd QFork|Cmd(Out _)=>true|_=>false end.
Definition flag(b:bool):=if b then 1 else 0.
Definition aux s:=match s with Rank a=>RadixRankPorts.arity a|Sort a=>RadixPorts.aux a
 |Cmd QLeaf|Cmd QFork|Cmd Build|Cmd First=>2|Cmd Collect|Cmd Query=>1|Cmd Release|Cmd ReleaseSaved=>3
 |Cmd(Out a)=>1+flag a|Cmd(Second a)=>2+flag a|Cmd RCopy|Cmd RBack=>4
 |Cmd(Flip a)=>3+flag a|Cmd(Put a)=>3+2*flag a end.
Definition v:=@var symbol nat.
Definition bus {A:Set}s (args:list(term symbol A)):=node(Cmd s)args.
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(x:term symbol A):=node(Sort(RadixPorts.Digit b))[x].
Definition fork {A:Set}(l r:term symbol A):=node(Sort RadixPorts.Branch)[l;r].
Definition single {A:Set}(k value:term symbol A):=node(Sort RadixPorts.Single)[k;value].
Definition spawn (s:cmd):graph symbol nat:=let a:=fun i=>@var symbol(option nat)(Some i)in
 fresh(beside(equation(a 0)(bus s[bus First[var None;a 2]]))(equation(a 1)(bus s[var None]))).
Definition start_both(t:RadixRankPorts.symbol):graph symbol nat:=let a:=fun i=>@var symbol(option nat)(Some i)in
 fresh(beside(equation(node(Rank t)[a 0;a 1])(bus Collect[bus First[var None;a 3]]))
             (equation(a 2)(bus Query[var None]))).
Definition table(p n:symbol):option(graph symbol nat):=match p,n with
 |Rank a,Rank b=>option_map(place Rank)(RadixRankPorts.table a b)
 |Sort a,Sort b=>option_map(place Sort)(RadixPorts.table a b)
 |Rank(RadixRankPorts.Lane b),Cmd Build=>Some(start_both(RadixRankPorts.Lane b))
 |Rank(RadixRankPorts.Branch c o a),Cmd Build=>Some(start_both(RadixRankPorts.Branch c o a))
 |Rank(RadixRankPorts.Branch _ _ _),Cmd Collect=>Some(spawn Collect)
 |Rank(RadixRankPorts.Lane _),Cmd Collect=>Some(equation(v 0)(bus RCopy[z;z;v 1;v 2]))
 |Cmd QFork,Cmd Query=>Some(spawn Query)
 |Cmd QLeaf,Cmd Query=>Some(equation(v 0)(bus(Flip false)[z;v 1;v 2]))
 |Rank(RadixRankPorts.Bit b),Cmd RCopy=>Some(equation(v 0)(bus RCopy[bit b(v 1);bit b(v 2);v 3;v 4]))
 |Rank RadixRankPorts.End,Cmd RCopy=>Some(equation(v 0)(bus RBack[z;v 1;v 2;v 3]))
 |Sort(RadixPorts.Digit b),Cmd RBack=>Some(equation(v 0)(bus RBack[bit b(v 1);v 2;v 3;v 4]))
 |Sort RadixPorts.EndKey,Cmd RBack=>Some(equation(v 2)(bus(Flip true)[z;v 0;v 1;v 3]))
 |Rank(RadixRankPorts.Bit b),Cmd(Flip true)=>Some(equation(v 0)(bus(Flip true)[bit b(v 1);v 2;v 3;v 4]))
 |Rank(RadixRankPorts.Bit b),Cmd(Flip false)=>Some(equation(v 0)(bus(Flip false)[bit b(v 1);v 2;v 3]))
 |Rank RadixRankPorts.End,Cmd(Flip true)=>Some(equation(v 0)(bus(Put true)[z;v 1;z;v 2;v 3]))
 |Rank RadixRankPorts.End,Cmd(Flip false)=>Some(equation(v 0)(bus(Put false)[z;v 1;v 2]))
 |Sort(RadixPorts.Digit b),Cmd(Put true)=>Some(equation(v 0)(bus(Put true)[bit b(v 1);bit b(v 2);bit b(v 3);v 4;v 5]))
 |Sort(RadixPorts.Digit b),Cmd(Put false)=>Some(equation(v 0)(bus(Put false)[bit b(v 1);bit b(v 2);v 3]))
 |Sort RadixPorts.EndKey,Cmd(Put true)=>Some(equation(bus(Out true)[single(bit false(v 0))(bit true(bit false(v 1)));single(v 2)(v 3)])(v 4))
 |Sort RadixPorts.EndKey,Cmd(Put false)=>Some(equation(bus(Out false)[single(bit true(v 0))(bit false(bit false(v 1)))])(v 2))
 |Cmd(Out true),Cmd First=>Some(equation(v 2)(bus(Second true)[v 0;v 1;v 3]))
 |Cmd(Out false),Cmd First=>Some(equation(v 1)(bus(Second false)[v 0;v 2]))
 |Cmd(Out true),Cmd(Second true)=>Some(equation(bus(Out true)[fork(v 2)(v 0);fork(v 3)(v 1)])(v 4))
 |Cmd(Out false),Cmd(Second true)=>Some(equation(bus(Out true)[fork(v 1)(v 0);v 2])(v 3))
 |Cmd(Out true),Cmd(Second false)=>Some(equation(bus(Out true)[fork(v 2)(v 0);v 1])(v 3))
 |Cmd(Out false),Cmd(Second false)=>Some(equation(bus(Out false)[fork(v 1)(v 0)])(v 2))
 |Cmd(Out true),Cmd Release=>Some(beside(equation(v 2)(node(Sort RadixPorts.Iterate)[v 0;v 4]))(equation(v 1)(v 3)))
 |Cmd(Out true),Cmd ReleaseSaved=>Some(beside(equation(v 3)(v 1))(equation(v 2)(node(Sort RadixPorts.Iterate)[v 0;v 4])))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 positive p && negb(positive n) && conserved(free_names g)(seq 0(aux p+aux n)) &&
 bound_ok g && graph_arity aux g && (size g<=?7) end.
Lemma all_rules p n:checked p n=true.
Proof.
 destruct p as [p|p|p],n as [n|n|n];destruct p,n;try reflexivity;
 repeat match goal with m:RadixRankPorts.mode|-_=>destruct m|k:RadixRankPorts.frame|-_=>destruct k|b:bool|-_=>destruct b end;reflexivity.
Qed.
Theorem signature:rules_well_formed positive aux table 7.
Proof. intros p n rhs T;pose proof(all_rules p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.

Definition lit:=literal symbol.
Fixpoint rank_word(bs:bytes):lit:=match bs with []=>Atom(Rank RadixRankPorts.End)[]
 |b::tl=>Atom(Rank(RadixRankPorts.Bit b))[rank_word tl]end.
Fixpoint sort_word(bs:bytes):lit:=match bs with []=>Atom(Sort RadixPorts.EndKey)[]
 |b::tl=>Atom(Sort(RadixPorts.Digit b))[sort_word tl]end.
Fixpoint lanes(t:RadixRankBits.bank bytes):lit:=match t with
 |lane b bs s=>Atom(Rank(RadixRankPorts.Lane b))[rank_word bs;rank_word s]
 |branch c o a l r=>Atom(Rank(RadixRankPorts.Branch c o a))[lanes l;lanes r]end.
Fixpoint asks(t:query_bank):lit:=match t with Leaf(s,h)=>Atom(Cmd QLeaf)[rank_word s;sort_word h]
 |Fork l r=>Atom(Cmd QFork)[asks l;asks r]end.
Fixpoint tree(t:rows):lit:=match t with Leaf(k,v)=>Atom(Sort RadixPorts.Single)[sort_word k;sort_word v]
 |Fork l r=>Atom(Sort RadixPorts.Branch)[tree l;tree r]end.
Definition look q:=match q with Both t _ | Writes t=>lanes t|Asks t=>asks t
 |Scalar(RankCopy xs _ _ _)|Scalar(AddrFlip xs _ _ _)=>rank_word xs
 |Scalar(RankBack xs _ _ _)|Scalar(AddrCopy xs _ _ _)=>sort_word xs end.
Definition op q:=match q with
 |Both _ q=>Form(Cmd Build)[asks q]|Writes _=>Form(Cmd Collect)[]|Asks _=>Form(Cmd Query)[]
 |Scalar(RankCopy _ t a s)=>Form(Cmd RCopy)[sort_word t;sort_word a;rank_word s]
 |Scalar(RankBack _ t a s)=>Form(Cmd RBack)[sort_word t;sort_word a;rank_word s]
 |Scalar(AddrFlip _ t d a)=>Form(Cmd(Flip(has a)))([sort_word t;sort_word d]++optional sort_word a)
 |Scalar(AddrCopy _ k d a)=>Form(Cmd(Put(has a)))([sort_word k;sort_word d]++
  match a with None=>[]|Some(s,r)=>[sort_word s;sort_word r]end)end.
Definition parts (v:bundle):=tree(fst v)::optional tree(snd v).
Definition result_lit (v:bundle):=Atom(Cmd(Out(has(snd v))))(parts v).
Definition first(_:unit):=Form(Cmd First)[].
Definition second(_:unit)(v:bundle):=Form(Cmd(Second(has(snd v))))(parts v).
Definition drawing {A:Set}:=@draw req unit bundle symbol look op result_lit first second A.
Lemma raised_lit {A:Set}x:raise(@material symbol A x)=material x. Proof. apply sub_material. Qed.
Lemma entered {A:Set} q(o:term symbol A):let '(u,w):=advance act q in stage positive table(drawing(Job q)o)w(drawing u o).
Proof.
 destruct q as [t dirs|t|t|s].
 - destruct t as [b bs x|c off a l r];apply edge;cbn [advance act drawing draw look op lanes material
    encounter positive table start_both bus agent first kind stored map List.app load nth option_map sub_graph sub_term RAMPortGraph.up RadixRankPorts.positive];
   rewrite ?raised_lit;reflexivity.
 - destruct t as [b bs x|c off a l r];apply edge;[reflexivity|].
   cbn [advance act drawing draw look op lanes material encounter positive table spawn bus agent first
    kind stored map List.app load nth option_map sub_graph sub_term RAMPortGraph.up RadixRankPorts.positive];rewrite ?raised_lit;reflexivity.
 - destruct t as [[s h]|l r];apply edge;[reflexivity|].
   cbn [advance act drawing draw look op asks material encounter positive table spawn bus agent first
    kind stored map List.app load nth option_map sub_graph sub_term RAMPortGraph.up RadixRankPorts.positive];rewrite ?raised_lit;reflexivity.
 - destruct s as [[|b xs] t a site|[|b xs] t a site|[|b xs] t d [a|]|[|b xs] k d [[s a]|]];apply edge;reflexivity.
Qed.
Theorem port_run {A:Set} q d w b (o:term symbol A):finishes act join(Job q)d w b ->
 RAMPortTrace.path positive table(drawing(Job q)o)d w(drawing(Returned b)o).
Proof. apply RadixReplyTraversal.port_trace.
 - intros;apply entered.
 - intros ? [] [w' [a|]];reflexivity.
 - intros ? [] [l [a|]] [r [b'|]];reflexivity.
Qed.
Print Assumptions signature.

Fixpoint writes(t:RadixRankBits.bank bytes):rows:=match t with
 |lane _ bs s=>Leaf(false::s,true::false::s++bs)
 |branch _ _ _ l r=>Fork(writes l)(writes r)end.
Fixpoint archives(t:RadixRankBits.bank bytes):rows:=match t with
 |lane _ bs s=>Leaf(s,rev bs)
 |branch _ _ _ l r=>Fork(archives l)(archives r)end.
Fixpoint queries(t:query_bank):rows:=match t with
 |Leaf(s,h)=>Leaf(true::s,false::false::s++h)
 |Fork l r=>Fork(queries l)(queries r)end.
Lemma writes_parts t:write_bundle t=(writes t,Some(archives t)).
Proof. induction t;[reflexivity|cbn [write_bundle writes archives];rewrite IHt1,IHt2;reflexivity]. Qed.
Lemma ask_parts t:ask_bundle t=(queries t,None).
Proof. induction t as [[s h]|l L r R];[reflexivity|cbn [ask_bundle queries];rewrite L,R;reflexivity]. Qed.
Lemma archive_readback t:map(fun r:cursor bytes=>(fst r,number(snd r)))(seq_of(archives t))=RadixRankBits.result t.
Proof. induction t;[reflexivity|cbn [seq_of archives RadixRankBits.result];now rewrite map_app,IHt1,IHt2]. Qed.
Lemma rank_bits {A:Set} bs:material(rank_word bs)=rename Rank(@material _ A (RadixRankPorts.bits bs)).
Proof. induction bs;cbn;congruence. Qed.
Lemma rank_tree {A:Set} t:material(lanes t)=rename Rank(@material _ A (RadixRankPorts.tree t)).
Proof. induction t;cbn [lanes RadixRankPorts.tree material rename map];rewrite ?rank_bits,?IHt1,?IHt2;reflexivity. Qed.
Lemma sort_bits {A:Set} bs:material(sort_word bs)=rename Sort(@RadixPorts.bits A bs).
Proof. induction bs;cbn;congruence. Qed.
Lemma sort_tree {A:Set} t:material(tree t)=rename Sort(@RadixPorts.tree A t).
Proof. induction t as [[k x]|l L r R];cbn [tree RadixPorts.tree RadixPorts.fork_term material rename map];rewrite ?sort_bits,?L,?R;reflexivity. Qed.
Definition begin {A:Set} aw t q (archive_out o:term symbol A):=equation
 (rename Rank(material(RadixRankPorts.tree t)))(bus Build[material(asks q);bus Release[rename Sort(RadixPorts.counter(S aw));archive_out;o]]).
Definition delivered {A:Set} aw t q (archive_out o:term symbol A):=beside
 (equation(rename Sort(RadixPorts.counter(S aw)))(node(Sort RadixPorts.Iterate)[rename Sort(RadixPorts.tree(Fork(writes t)(queries q)));o]))
 (equation(rename Sort(RadixPorts.tree(archives t)))archive_out).
Definition begin_saved {A:Set} aw t q (archive_out o:term symbol A):=equation
 (rename Rank(material(RadixRankPorts.tree t)))(bus Build[material(asks q);bus ReleaseSaved[rename Sort(RadixPorts.counter(S aw));archive_out;o]]).
Definition delivered_saved {A:Set} aw t q (archive_out o:term symbol A):=beside
 (equation archive_out(rename Sort(RadixPorts.tree(archives t))))
 (equation(rename Sort(RadixPorts.counter(S aw)))(node(Sort RadixPorts.Iterate)[rename Sort(RadixPorts.tree(Fork(writes t)(queries q)));o])).
Theorem next_dispatch {A:Set} aw vw t q(archive_out o:term symbol A):
 address_width t aw->RadixRankBits.width t vw->Forall(fun x:bytes*bytes=>length(fst x)=aw)(seq_of q)->
 exists d w,
 RAMPortTrace.path positive table(begin aw t q archive_out o)d w(delivered aw t q archive_out o) /\
 d<=3*Nat.max(RadixRankPorts.height t)(RadixPartition.height q)+2*vw+2*aw+9 /\
 w<=(2*vw+2*aw+8)*RadixRankPorts.leaves t+(2*aw+6)*RadixPartition.leaves q.
Proof.
 intros Addr RankWidth QS;destruct(@write_exec t aw vw Addr RankWidth)as [dw [ww [WR [D W]]]].
 destruct(@ask_exec q aw QS)as [dq [wq [QR [E F]]]].
 destruct(@fork_run _ _ _ act join (Both t q) _ _ _ _ _ _ _ _ _ eq_refl WR QR)as [g [Go B]].
 set(cont:=bus Release[rename Sort(RadixPorts.counter(S aw));archive_out;o]).
 pose proof(port_run cont Go)as P;rewrite writes_parts,ask_parts in P;cbn [join fst snd RadixPartition.append] in P.
 change (RAMPortTrace.path positive table (equation(material(lanes t))(bus Build[material(asks q);cont]))g (1+(ww+wq+2))
  (equation(bus(Out true)[material(tree(Fork(writes t)(queries q)));material(tree(archives t))])cont))in P.
 rewrite rank_tree,!sort_tree in P.
 exists(g+1),(1+(ww+wq+2)+1);split;[|lia]. eapply RAMPortTrace.link;[exact P|].
 apply RAMPortTrace.one,firing;reflexivity.
Qed.
Theorem terminal_writes {A:Set} aw vw t (o:term symbol A):
 address_width t aw->RadixRankBits.width t vw->exists d w,
 RAMPortTrace.path positive table (equation(rename Rank(material(RadixRankPorts.tree t)))(bus Collect[o]))d w
 (equation(bus(Out true)[rename Sort(RadixPorts.tree(writes t));rename Sort(RadixPorts.tree(archives t))])o) /\
 d<=3*RadixRankPorts.height t+2*vw+2*aw+5 /\ w+3<=(2*vw+2*aw+8)*RadixRankPorts.leaves t.
Proof.
 intros F G;destruct(@write_exec t aw vw F G)as [d [w [Go Bound]]]. exists d,w;split;[|exact Bound].
 pose proof(port_run o Go)as P;rewrite writes_parts in P.
 change(RAMPortTrace.path positive table(equation(material(lanes t))(bus Collect[o]))d w
  (equation(bus(Out true)[material(tree(writes t));material(tree(archives t))])o))in P.
 now rewrite rank_tree,!sort_tree in P.
Qed.
Print Assumptions archive_readback.
Print Assumptions next_dispatch.
Print Assumptions terminal_writes.
