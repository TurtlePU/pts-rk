From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixRankBits RadixRankPorts RadixInstalledRank 
 RadixReplyTraversal RadixOpenPorts RadixGatherSeed.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Boot|Flag|ToNumber|Swap|Out|Count|Reverse|Address|Token|First|Second|Done.
Inductive symbol:Set:=R(s:RadixRankPorts.symbol)|C(c:cmd).
Definition positive s:=match s with R s=>RadixRankPorts.positive s|C Done=>true|_=>false end.
Definition aux s:=match s with R s=>RadixRankPorts.arity s|C Boot|C Address|C Token=>3|C Count|C Reverse=>4
 |C First|C Second|C ToNumber=>2|_=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c (xs:list(term symbol A)):=node(C c)xs.
Definition z {A:Set}:term symbol A:=node(R RadixRankPorts.End)[].
Definition bit {A:Set} b(x:term symbol A):=node(R(RadixRankPorts.Bit b))[x].
Definition row {A:Set} b(x y:term symbol A):=node(R(RadixRankPorts.Lane b))[x;y].
Definition fork {A:Set} (x y:term symbol A):=node(R(RadixRankPorts.Branch false false false))[x;y].
Definition done_ {A:Set} (x o:term symbol A):=equation(bus Done[x])o.
Definition spawn c:=let s:=fun i=>@var symbol(option nat)(Some i) in fresh(beside
 (equation(s 0)(bus c[bus First[var None;s 2]]))(equation(s 1)(bus c[var None]))).
Definition booted {A:Set} (t counter o:term symbol A):=equation t(bus Flag[bus ToNumber[counter;bus Out[o]]]).
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |R a,R b=>option_map(place R)(RadixRankPorts.table a b)
 |R RadixRankPorts.End,C Boot=>Some(booted(row false z(v 0))(v 1)(v 2))
 |R(RadixRankPorts.Lane false),C Boot=>Some(booted(fork(row false(v 0)(v 1))(row false z(v 2)))(v 3)(v 4))
 |R(RadixRankPorts.Branch false false false),C Boot=>Some(booted(fork(fork(v 0)(v 1))(row false z(v 2)))(v 3)(v 4))
 |R(RadixRankPorts.Lane false),C Flag=>Some(done_(row true(v 0)(v 1))(v 2))
 |R(RadixRankPorts.Branch _ _ _),C Flag=>Some(spawn Flag)
 |R(RadixRankPorts.Lane _),C Swap=>Some(equation(v 0)(bus Count[z;z;v 1;v 2]))
 |R(RadixRankPorts.Branch _ _ _),C Swap=>Some(spawn Swap)
 |C Done,C First=>Some(equation(v 1)(bus Second[v 0;v 2]))
 |C Done,C Second=>Some(done_(fork(v 1)(v 0))(v 2))
 |C Done,C ToNumber=>Some(equation(v 1)(node(R RadixRankPorts.Loop)[v 0;bus Swap[v 2]]))
 |C Done,C Out=>Some(equation(v 0)(v 1))
 |R(RadixRankPorts.Bit b),C Count=>Some(equation(v 0)(bus Count[bit b(v 1);bit false(v 2);v 3;v 4]))
 |R RadixRankPorts.End,C Count=>Some(equation(v 0)(bus Reverse[z;v 1;v 2;v 3]))
 |R(RadixRankPorts.Bit b),C Reverse=>Some(equation(v 0)(bus Reverse[bit b(v 1);v 2;v 3;v 4]))
 |R RadixRankPorts.End,C Reverse=>Some(equation(v 0)(bus Address[v 1;v 2;v 3]))
 |R(RadixRankPorts.Bit b),C Address=>Some(equation(v 0)(bus Address[bit b(v 1);v 2;v 3]))
 |R RadixRankPorts.End,C Address=>Some(equation(v 1)(bus Token[z;bit false(v 0);v 2]))
 |R(RadixRankPorts.Bit b),C Token=>Some(equation(v 0)(bus Token[bit b(v 1);v 2;v 3]))
 |R RadixRankPorts.End,C Token=>Some(done_(row false(v 0)(v 1))(v 2))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 positive p && negb(positive n) && conserved(free_names g)(seq 0(aux p+aux n)) &&
 bound_ok g && graph_arity aux g && (size g<=?7) end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p as [p|p],n as [n|n];destruct p,n;
 repeat match goal with m:RadixRankPorts.mode|-_=>destruct m|k:RadixRankPorts.frame|-_=>destruct k|b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive aux table 7.
Proof.
 intros p n rhs T;pose proof(all_rows p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok.
Qed.

Definition lit:=literal symbol.
Fixpoint word (w:bytes):lit:=match w with []=>Atom(R RadixRankPorts.End)[]|b::tl=>Atom(R(RadixRankPorts.Bit b))[word tl]end.
Fixpoint raw (t:rope bytes):lit:=match t with Leaf x=>Atom(R(RadixRankPorts.Lane false))[word [];word x]
 |Fork l r=>Atom(R(RadixRankPorts.Branch false false false))[raw l;raw r]end.
Fixpoint rows(t:RadixRankBits.bank bytes):lit:=match t with lane b bs x=>Atom(R(RadixRankPorts.Lane b))[word bs;word x]
 |branch c o a l r=>Atom(R(RadixRankPorts.Branch c o a))[rows l;rows r]end.
Definition look q:=match q with RadixGatherSeed.Flag t=>raw t|RadixGatherSeed.Swap t=>rows t
 |Word(RadixGatherSeed.Count xs _ _ _)|Word(RadixGatherSeed.Reverse xs _ _ _)|Word(RadixGatherSeed.Address xs _ _)|Word(RadixGatherSeed.Token xs _ _)=>word xs end.
Definition op q:=match q with RadixGatherSeed.Flag _=>Form(C Flag)[]|RadixGatherSeed.Swap _=>Form(C Swap)[]
 |Word(RadixGatherSeed.Count _ t z v)=>Form(C Count)[word t;word z;word v]
 |Word(RadixGatherSeed.Reverse _ t z v)=>Form(C Reverse)[word t;word z;word v]
 |Word(RadixGatherSeed.Address _ z v)=>Form(C Address)[word z;word v]
 |Word(RadixGatherSeed.Token _ t s)=>Form(C Token)[word t;word s] end.
Definition response t:=Atom(C Done)[rows t].
Definition first(_:unit):=Form(C First)[].
Definition second(_:unit)t:=Form(C Second)[rows t].
Definition drawing {A:Set}:=@draw req unit (RadixRankBits.bank bytes) symbol look op response first second A.
Lemma raised {A:Set}x:raise(@material symbol A x)=material x. Proof. apply sub_material. Qed.
Lemma entered {A:Set} q(o:term symbol A):let '(u,w):=advance RadixGatherSeed.step q in
 stage positive table (drawing(Job q)o)w(drawing u o).
Proof.
 destruct q as [[x|l r]|[b bs x|c e a l r]|[[|b xs] t z v|[|b xs] t z v|[|b xs] z v|[|b xs] t s]];
 repeat match goal with b:bool|-_=>destruct b end;try (apply edge;reflexivity);apply edge;cbn [drawing draw look op advance RadixGatherSeed.step rows raw material encounter
 positive RadixRankPorts.positive table spawn bus agent first kind stored map List.app load nth option_map sub_graph sub_term RAMPortGraph.up];rewrite ?raised;reflexivity.
Qed.
Lemma port_run {A:Set} q d w b (o:term symbol A):finishes RadixGatherSeed.step RadixGatherSeed.join(Job q)d w b ->
 RAMPortTrace.path positive table (drawing(Job q)o)d w(drawing(Returned b)o).
Proof. apply RadixReplyTraversal.port_trace.
 - intros;apply entered.
 - intros ? [] x;reflexivity.
 - intros ? [] l r;reflexivity.
Qed.
Lemma rank_bits {A:Set} bs: @material symbol A (word bs)=material (RadixOpenPorts.lit R(RadixRankPorts.bits bs)).
Proof. induction bs;cbn;congruence. Qed.
Lemma rank_value {A:Set} t:material(rows t)=@RadixInstalledRank.value symbol R A t.
Proof. induction t;unfold RadixInstalledRank.value in *;cbn [rows RadixRankPorts.tree RadixOpenPorts.lit material map];rewrite ?rank_bits,?IHt1,?IHt2;reflexivity. Qed.
Definition raw_input {A:Set} v f t(o:term symbol A):=equation
 (match t with None=>z|Some a=>material(raw a)end)
 (bus Boot[material(word(repeat false v));RadixInstalledRank.counter R f;o]).
Theorem token_seed {A:Set} v f t(o:term symbol A):Forall(fun x:bytes=>length x=v)(opt_contents t) ->
 let padded:=pad v t in let K:=RadixPartition.leaves padded in let H:=RadixPartition.height padded in
 exists d w,RAMPortTrace.path positive table (raw_input v f t o)d w (equation(material(rows(level_zero f v t)))o) /\
 d<=1+(3*H+1)+1+(1+f*(6*H+5))+(3*H+3*f+v+5)+1 /\
 w<=1+4*K+1+(1+f*(8*K+3))+(3*f+v+8)*K+1.
Proof.
 intros Width p K H. assert (Good:Forall(fun x:bytes=>length x=v)(seq_of p)).
 { unfold p;rewrite padded_contents,Forall_app;split;[exact Width|constructor;[apply repeat_length|constructor]]. }
 set (out:=bus Out[o]). set (cont:=bus ToNumber[RadixInstalledRank.counter R f;out]).
 destruct(flag_exec p)as [a [b [Flagged [A1 B1]]]].
 destruct(@RadixInstalledRank.run symbol R positive table (fun _=>eq_refl)
 (ltac:(intros x y;destruct x,y;repeat match goal with b:bool|-_=>destruct b end;reflexivity)) f (units p) A (bus Swap[out]))as [dr [Run D]].
 destruct (@swap_exec (numbered f p) f v (number_width _ _)(tokens_numbered f p Good)) as [c [j [Swapped [Dc J]]]].
 destruct (rank_shape p 0) as [L Hv];change (RadixRankPorts.leaves(units p)=K) in L;change (RadixRankPorts.height(units p)=H) in Hv.
 destruct (rank_shape p f) as [N M];change (RadixRankPorts.leaves(numbered f p)=K) in N;change (RadixRankPorts.height(numbered f p)=H) in M.
 change (dr<=1+f*(6*RadixRankPorts.height(units p)+5)) in D. change (c<=3*RadixRankPorts.height(numbered f p)+3*f+v+5) in Dc. change (j+3<=(3*f+v+8)*RadixRankPorts.leaves(numbered f p)) in J. rewrite Hv in D;rewrite M in Dc;rewrite N in J;fold H in A1;fold K in B1.
 set (wr:=f*(2*(4*RadixRankPorts.leaves(units p)-3)+3)+1).
 exists(1+(a+(1+(dr+(c+1))))),(1+(b+(1+(wr+(j+1)))));split.
 - eapply RAMPortTrace.step with (u:=drawing(Job(RadixGatherSeed.Flag p))cont);[apply firing;destruct t as [[x|l r]|];reflexivity|].
   eapply link;[apply port_run,Flagged|].
   eapply RAMPortTrace.step with(u:=RadixInstalledRank.start R f(units p)(bus Swap[out]));[|].
   + apply firing. change (encounter positive table (node(C Done)[material(rows(units p))])cont=Some(RadixInstalledRank.start R f(units p)(bus Swap[out]))).
     rewrite rank_value;reflexivity.
   + eapply link;[exact Run|]. eapply link with (h:=drawing(Returned(swapped(numbered f p)))out);[|apply one,firing;reflexivity].
     change (Nat.iter f (@pass bytes)(units p)) with (numbered f p). rewrite <-rank_value.
     exact (port_run out Swapped).
 - unfold wr;rewrite L;split;[lia|].
   assert (B:f*(2*(4*K-3)+3)<=f*(8*K+3)) by (apply Nat.mul_le_mono_l;lia);lia.
Qed.
Print Assumptions signature.
Print Assumptions token_seed.
