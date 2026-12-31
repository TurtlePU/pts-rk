From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixReplyTraversal RadixScatterNextAffine.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive final_code:Set:=Tag(fallback:bool)|HighBit(fallback:bool)(next:final_code)
 |LowBit(cap fallback:bool)(next:final_code).
Record row:Set:=Row {valid:bool; columns:list column; ending:final_code}.
Definition answer:=rope bytes.
Definition choose (use clip cap fallback b:bool):=if use:bool then if clip:bool then cap else b else fallback.
Fixpoint evaluate_out p (use clip:bool)(sum acc:bytes):bytes:=match p with
 |Tag b=>(if use then false else b)::acc
 |HighBit b tl=>evaluate_out tl use clip sum((negb use && b)::acc)
 |LowBit cap b tl=>evaluate_out tl use clip (List.tl sum)(choose use clip cap b(hd false sum)::acc) end.
Definition evaluate ok cs p f acc := let '(g,bs):=RadixScatterNextAffine.advance cs f in
 evaluate_out p (usable ok g)(clipped g)(rev bs++acc)[].
Definition value x:=evaluate(valid x)(columns x)(ending x)zero [].
Fixpoint mapped(t:rope row):answer:=match t with Leaf x=>Leaf(value x)|Fork l r=>Fork(mapped l)(mapped r)end.

Inductive request:Set:=
 | Start(t:rope row)|Select(t:rope row)|SkipKey(x:row)|ReadFlag(x:row)
 | Loop(ok:bool)(cs:list column)(p:final_code)(f:flags)(acc:bytes)
 | Low(ok:bool)(c:column)(cs:list column)(p:final_code)(f:flags)(acc:bytes)
 | High(ok:bool)(c:column)(cs:list column)(p:final_code)(f:flags)(acc:bytes)
 | Source(ok:bool)(c:column)(cs:list column)(p:final_code)(f:flags)(acc:bytes)
 | Close(use clip:bool)(p:final_code)(sum:bytes)
 | Out(use clip:bool)(p:final_code)(sum acc:bytes)
 | OutputBit(use clip cap fallback:bool)(p:final_code)(sum acc:bytes)
 | Drop(tag:bool)(sum acc:bytes).
Definition merge(_:unit):answer->answer->answer:=@Fork bytes.
Definition act(q:request):action request unit answer:=match q with
 |Start t=>Again(Select t)|Select(Leaf x)=>Again(SkipKey x)
 |Select(Fork l r)=>ForkJobs tt(Start l)(Start r)
 |SkipKey x=>Again(ReadFlag x)|ReadFlag x=>Again(Loop(valid x)(columns x)(ending x)zero [])
 |Loop ok [] p f acc=>Again(Close(usable ok f)(clipped f)p acc)
 |Loop ok(c::cs)p f acc=>Again(Low ok c cs p f acc)
 |Low ok c cs p f acc=>Again(High ok c cs p f acc)
 |High ok c cs p f acc=>Again(Source ok c cs p f acc)
 |Source ok c cs p f acc=>let '(g,b):=update c f in Again(Loop ok cs p g(b::acc))
 |Close use clip p sum=>Again(Out use clip p sum [])
 |Out use _ (Tag b) sum acc=>Again(Drop(if use then false else b)sum acc)
 |Out use clip(HighBit b tl)sum acc=>Again(Out use clip tl sum ((negb use && b)::acc))
 |Out use clip(LowBit cap b tl)sum acc=>Again(OutputBit use clip cap b tl sum acc)
 |OutputBit use clip cap b tl sum acc=>Again(Out use clip tl(List.tl sum)(choose use clip cap b(hd false sum)::acc))
 |Drop b [] acc=>Emit(Leaf(b::acc))|Drop b(_::bs)acc=>Again(Drop b bs acc) end.
Fixpoint steps p n:=match p with Tag _=>2+n|HighBit _ tl=>S(steps tl n)|LowBit _ _ tl=>2+steps tl(Nat.pred n)end.
Lemma drop_go b bs acc:finishes act merge(Job(Drop b bs acc))(S(length bs))(S(length bs))(Leaf(b::acc)).
Proof. induction bs;[apply emit_run;reflexivity|eapply again_run;[reflexivity|exact IHbs]]. Qed.
Lemma out_go p use clip :forall bs acc,finishes act merge(Job(Out use clip p bs acc))(steps p(length bs))(steps p(length bs))
 (Leaf(evaluate_out p use clip bs acc)).
Proof. induction p;intros;cbn [evaluate_out steps];[eapply again_run;[reflexivity|apply drop_go]|eapply again_run;[reflexivity|apply IHp]|].
 do 2(eapply again_run;[reflexivity|]);destruct bs;apply IHp. Qed.
Lemma loop_go cs ok p f acc:
 let '(g,bits):=RadixScatterNextAffine.advance cs f in
 let n:=4*length cs+2+steps p (length bits+length acc) in
 finishes act merge(Job(Loop ok cs p f acc)) n n (Leaf(evaluate ok cs p f acc)).
Proof.
 revert f acc;induction cs as [|c cs IH];intros f acc.
 - cbn [RadixScatterNextAffine.advance length Nat.mul Nat.add evaluate rev List.app]. do 2(eapply again_run;[reflexivity|]);apply out_go.
 - destruct(update c f)as [g b]eqn:E;specialize(IH g(b::acc));cbn [RadixScatterNextAffine.advance];rewrite E;
   destruct(RadixScatterNextAffine.advance cs g)as [s rest]eqn:R.
   unfold evaluate;cbn [RadixScatterNextAffine.advance];rewrite E,R;cbn [rev length];
   unfold evaluate in IH;rewrite R in IH;rewrite <-app_assoc;cbn [List.app].
   replace (4*S(length cs)+2+steps p(S(length rest)+length acc))with
     (S(S(S(S(4*length cs+2+steps p(length rest+length(b::acc)))))))by(cbn [length];replace(S(length rest)+length acc) with (length rest+S(length acc)) by lia;lia).
   do 3(eapply again_run;[reflexivity|]);eapply again_run;[cbn [act];now rewrite E|exact IH].
Qed.
Fixpoint high_code high tail:=match high with []=>tail|b::tl=>HighBit b(high_code tl tail)end.
Fixpoint low_code (bs:list(bool*bool)) tag:=match bs with []=>Tag tag|(c,b)::tl=>LowBit c b(low_code tl tag)end.
Definition script hi sel tag:=high_code hi(low_code sel tag).
Lemma high_steps hi tail n:steps(high_code hi tail)n=length hi+steps tail n.
Proof. induction hi;cbn;congruence. Qed.
Lemma low_steps sel tag :steps(low_code sel tag)(length sel)=2*length sel+2.
Proof. induction sel as [|[x y] tl IH];cbn [low_code length steps Nat.pred];lia. Qed.
Definition fits f x:=length(columns x)=f /\ exists hi sel tag,ending x=script hi sel tag /\ length hi=f /\ length sel=f.
Theorem execute f t:Forall(fits f)(seq_of t)->exists d w,finishes act merge(Job(Start t))d w(mapped t)/\
 d<=4*height t+7*f+8 /\ w+4<=(7*f+12)*leaves t.
Proof.
 induction t as [x|l L r R];intro H.
 - pose proof(proj1(Forall_forall _ _)H x ltac:(now left))as [N [hi [sel [tag[P [A B]]]]]].
   pose proof(loop_go(columns x)(valid x)(ending x)zero [])as Run.
   pose proof(advance_width(columns x)zero)as W;destruct(RadixScatterNextAffine.advance(columns x)zero)as [g bs];
   cbn [snd length]in Run,W;rewrite Nat.add_0_r,W,N in Run.
   assert(Sz:steps(ending x)f=3*f+2).
   { rewrite P;unfold script;rewrite high_steps,<-B,low_steps;lia. }
   rewrite Sz in Run. do 2 eexists;split;[do 4(eapply again_run;[reflexivity|]);exact Run|cbn [height leaves];lia].
 - apply Forall_app in H as [A B];destruct(L A)as [dl[wl[X [D W]]]],(R B)as [dr[wr[Y [E V]]]].
   destruct(@fork_run _ _ _ act merge(Select(Fork l r)) _ _ _ _ _ _ _ _ _ eq_refl X Y)as [d [Go Span]].
   do 2 eexists;split;[eapply again_run;[reflexivity|exact Go]|cbn [height leaves];rewrite Nat.mul_add_distr_l;lia].
Qed.

Inductive cmd:Set:= DirLeaf|DirFork|DigitJob(p:fixed_bits)|EndDigits|Top(b:bool)|Value(c b:bool)|Head(b:bool)|Done
 |Begin|JoinNode|JoinLeaf|Skip|Flag|Tick(ok:bool)(f:flags)|GetLow(ok:bool)(p:fixed_bits)(f:flags)
 |GetHigh(ok:bool)(p:fixed_bits)(l:bool)(f:flags)|GetSource(ok:bool)(p:fixed_bits)(l h:bool)(f:flags)
 |Finish(use clip:bool)|Produce(use clip:bool)|Choose(use clip cap b:bool)|Discard(tag:bool)|First|Second.
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Cmd(s:cmd).
Definition positive s:=match s with Sort a=>RadixPorts.positive a|Cmd DirLeaf|Cmd DirFork|Cmd(DigitJob _)|Cmd EndDigits
 |Cmd(Top _)|Cmd(Value _ _)|Cmd(Head _)|Cmd Done=>true|_=>false end.
Definition aux s:=match s with Sort a=>RadixPorts.aux a|Cmd DirFork|Cmd Begin|Cmd Flag|Cmd(Discard _)|Cmd First|Cmd Second=>2
 |Cmd(Head _)=>0|Cmd DirLeaf|Cmd(DigitJob _)|Cmd EndDigits|Cmd(Top _)|Cmd(Value _ _)|Cmd Done=>1|_=>3 end.
Definition v:=@var symbol nat.
Definition bus {A:Set}s(args:list(term symbol A)):=node(Cmd s)args.
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(Sort(RadixPorts.Digit b))[t].
Definition spawn:graph symbol nat:=let a:=fun i=>@var symbol(option nat)(Some i)in
 fresh(beside(equation(a 2)(bus Begin[a 0;bus First[var None;a 4]]))(equation(a 3)(bus Begin[a 1;var None]))).
Definition table(p n:symbol):option(graph symbol nat):=match p,n with
 |Sort a,Sort b=>option_map(place Sort)(RadixPorts.table a b)
 |Sort RadixPorts.Single,Cmd Begin=>Some(equation(v 2)(bus JoinLeaf[v 0;v 1;v 3]))
 |Sort RadixPorts.Branch,Cmd Begin=>Some(equation(v 2)(bus JoinNode[v 0;v 1;v 3]))
 |Cmd DirFork,Cmd JoinNode=>Some spawn
 |Cmd DirLeaf,Cmd JoinLeaf=>Some(equation(v 1)(bus Skip[v 2;v 0;v 3]))
 |Sort RadixPorts.EndKey,Cmd Skip=>Some(equation(v 0)(bus Flag[v 1;v 2]))
 |Sort(RadixPorts.Digit ok),Cmd Flag=>Some(equation(v 1)(bus(Tick ok zero)[v 0;z;v 2]))
 |Cmd(DigitJob p),Cmd(Tick ok f)=>Some(equation(v 1)(bus(GetLow ok p f)[v 0;v 2;v 3]))
 |Sort(RadixPorts.Digit l),Cmd(GetLow ok p f)=>Some(equation(v 0)(bus(GetHigh ok p l f)[v 1;v 2;v 3]))
 |Sort(RadixPorts.Digit h),Cmd(GetHigh ok p l f)=>Some(equation(v 0)(bus(GetSource ok p l h f)[v 1;v 2;v 3]))
 |Sort(RadixPorts.Digit s),Cmd(GetSource ok p l h f)=>
   let '(g,b):=update(p,Stored l h s)f in Some(equation(v 1)(bus(Tick ok g)[v 0;bit b(v 2);v 3]))
 |Cmd EndDigits,Cmd(Tick ok f)=>Some(equation(v 1)(bus(Finish(usable ok f)(clipped f))[v 0;v 2;v 3]))
 |Sort RadixPorts.EndKey,Cmd(Finish use clip)=>Some(equation(v 0)(bus(Produce use clip)[v 1;z;v 2]))
 |Cmd(Top b),Cmd(Produce use clip)=>Some(equation(v 0)(bus(Produce use clip)[v 1;bit(negb use && b)(v 2);v 3]))
 |Cmd(Value c b),Cmd(Produce use clip)=>Some(equation(v 1)(bus(Choose use clip c b)[v 0;v 2;v 3]))
 |Cmd(Head b),Cmd(Produce use _)=>Some(equation(v 0)(bus(Discard(if use then false else b))[v 1;v 2]))
 |Sort(RadixPorts.Digit x),Cmd(Choose use clip c b)=>Some(equation(v 1)(bus(Produce use clip)[v 0;bit(choose use clip c b x)(v 2);v 3]))
 |Sort RadixPorts.EndKey,Cmd(Choose use clip c b)=>Some(equation(v 0)(bus(Produce use clip)[z;bit(choose use clip c b false)(v 1);v 2]))
 |Sort(RadixPorts.Digit _),Cmd(Discard b)=>Some(equation(v 0)(bus(Discard b)[v 1;v 2]))
 |Sort RadixPorts.EndKey,Cmd(Discard b)=>Some(equation(bus Done[node(Sort RadixPorts.Single)[z;bit b(v 0)]])(v 1))
 |Cmd Done,Cmd First=>Some(equation(v 1)(bus Second[v 0;v 2]))
 |Cmd Done,Cmd Second=>Some(equation(bus Done[node(Sort RadixPorts.Branch)[v 1;v 0]])(v 2))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 positive p && negb(positive n) && conserved(free_names g)(seq 0(aux p+aux n)) &&
 bound_ok g && graph_arity aux g && (size g<=?5) end.
Lemma all_rules p n:checked p n=true.
Proof.
 destruct p as [p|p],n as [n|n];destruct p,n;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity.
Qed.
Theorem signature:rules_well_formed positive aux table 5.
Proof. intros p n rhs T;pose proof(all_rules p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition lit:=literal symbol.
Fixpoint word(bs:bytes):lit:=match bs with []=>Atom(Sort RadixPorts.EndKey)[]|b::tl=>Atom(Sort(RadixPorts.Digit b))[word tl]end.
Fixpoint final_program (p:final_code):lit:=match p with Tag b=>Atom(Cmd(Head b))[]
 | HighBit b p=>Atom(Cmd(Top b))[final_program p]|LowBit c b p=>Atom(Cmd(Value c b))[final_program p]end.
Fixpoint code (ps:list fixed_bits)(p:final_code):lit:=match ps with
 |[]=>Atom(Cmd EndDigits)[final_program p]|x::tl=>Atom(Cmd(DigitJob x))[code tl p]end.
Definition program (cs:list column) p:=code(map fst cs)p.
Fixpoint directory t:lit:=match t with Leaf x=>Atom(Cmd DirLeaf)[program(columns x)(ending x)]
 |Fork l r=>Atom(Cmd DirFork)[directory l;directory r]end.
Definition payload x:=valid x::interleave(columns x).
Fixpoint raw t:lit:=match t with Leaf x=>Atom(Sort RadixPorts.Single)[word [];word(payload x)]
 |Fork l r=>Atom(Sort RadixPorts.Branch)[raw l;raw r]end.
Fixpoint restored(t:answer):lit:=match t with Leaf a=>Atom(Sort RadixPorts.Single)[word [];word a]
 |Fork l r=>Atom(Sort RadixPorts.Branch)[restored l;restored r]end.
Definition look q:=match q with
 |Start t=>raw t|Select t=>directory t|SkipKey _=>word []|ReadFlag x=>word(payload x)
 |Loop _ cs p _ _=>program cs p|Low _ c cs _ _ _=>word(interleave(c::cs))
 |High _ (_,d) cs _ _ _=>word(hi d::src d::interleave cs)
 |Source _ (_,d) cs _ _ _=>word(src d::interleave cs)
 |Close _ _ _ _=>word []|Out _ _ p _ _=>final_program p|OutputBit _ _ _ _ _ sum _|Drop _ sum _=>word sum end.
Definition handle q:=match q with
 |Start t=>Form(Cmd Begin)[directory t]
 |Select(Leaf x)=>Form(Cmd JoinLeaf)[word [];word(payload x)]|Select(Fork l r)=>Form(Cmd JoinNode)[raw l;raw r]
 |SkipKey x=>Form(Cmd Skip)[word(payload x);program(columns x)(ending x)]
 |ReadFlag x=>Form(Cmd Flag)[program(columns x)(ending x)]
 |Loop ok cs _ f a=>Form(Cmd(Tick ok f))[word(interleave cs);word a]
 |Low ok (st,d) cs p f a=>Form(Cmd(GetLow ok st f))[program cs p;word a]
 |High ok (st,d) cs p f a=>Form(Cmd(GetHigh ok st (lo d) f))[program cs p;word a]
 |Source ok (st,d) cs p f a=>Form(Cmd(GetSource ok st(lo d)(hi d)f))[program cs p;word a]
 |Close u c p a=>Form(Cmd(Finish u c))[final_program p;word a]
 |Out u c _ s a=>Form(Cmd(Produce u c))[word s;word a]
 |OutputBit u c cap b p _ a=>Form(Cmd(Choose u c cap b))[final_program p;word a]
 |Drop b _ a=>Form(Cmd(Discard b))[word a] end.
Definition reply t:=Atom(Cmd Done)[restored t].
Definition first(_:unit):=Form(Cmd First)[].
Definition second(_:unit)t:=Form(Cmd Second)[restored t].
Definition drawing {A:Set}:=@draw request unit answer symbol look handle reply first second A.
Lemma raised_lit {A:Set}x:raise(@material symbol A x)=material x. Proof. apply sub_material. Qed.
Lemma entered {A:Set} q(o:term symbol A):
 let '(u,w):=RadixReplyTraversal.advance act q in stage positive table(drawing(Job q)o)w(drawing u o).
Proof.
 destruct q as [t|t|x|x|ok [|[p d] cs] e f a|ok [p [l h s]] cs e f a|ok [p [l h s]] cs e f a|
   ok [p [l h s]] cs e f a|u c e a|u c [b|b tl|cap b tl] s a|u c cap b tl [|d s] a|b [|d s] a];try(apply edge;reflexivity).
 - destruct t;apply edge;reflexivity.
 - destruct t;apply edge;[reflexivity|]. cbn [advance act drawing draw look handle directory raw material
   encounter positive table spawn bus agent first kind stored map List.app load nth option_map sub_graph sub_term RAMPortGraph.up];rewrite !raised_lit;reflexivity.
Qed.
Theorem port_run {A:Set} q d w b (o:term symbol A):finishes act merge(Job q)d w b->
 RAMPortTrace.path positive table(drawing(Job q)o)d w(drawing(Returned b)o).
Proof. apply RadixReplyTraversal.port_trace.
 - intros;apply entered.
 - intros ? [] r;reflexivity.
 - intros ? [] l r;reflexivity.
Qed.
Definition physical {A:Set} t (o:term symbol A):=equation(material(raw t))(bus Begin[material(directory t);o]).
Theorem affine_pass {A:Set} f t(o:term symbol A):Forall(fits f)(seq_of t)->
 exists d w,RAMPortTrace.path positive table(physical t o)d w(equation(bus Done[material(restored(mapped t))])o) /\
 d<=4*height t+7*f+8 /\ w+4<=(7*f+12)*leaves t.
Proof. intro Fit;destruct(@execute f t Fit)as [d[w[Go Bounds]]];exists d,w;split;[exact(port_run o Go)|exact Bounds]. Qed.
Print Assumptions affine_pass.
Print Assumptions signature.
