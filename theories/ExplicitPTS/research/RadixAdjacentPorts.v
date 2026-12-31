From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixRankBits RadixRankPorts RadixAdjacent RadixReplyTraversal.
From PTSrk.ExplicitPTS.research Require RadixPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive symbol :=
 | R (s:RadixRankPorts.symbol) | Seen (d b:bool) | Saved (b:bool) | Value (b:bool)
 | Raise | Take (d:bool) | Lower (n:option bool) | First (upwards:bool) | Second (upwards b:bool)
 | Iterate | StartDown | Resume | SortOp (s:RadixPorts.symbol) | StartKeys | StartRank.
Definition sort_label s := match s with
 |RadixPorts.Single=>R(RadixRankPorts.Lane false)
 |RadixPorts.Branch=>R(RadixRankPorts.Branch false false false)
 |RadixPorts.EndKey=>R RadixRankPorts.End
 |RadixPorts.Digit b=>R(RadixRankPorts.Bit b)
 |s=>SortOp s end.
Definition sort_view p := match p with
 |R(RadixRankPorts.Lane false)=>Some RadixPorts.Single
 |R(RadixRankPorts.Branch false false false)=>Some RadixPorts.Branch
 |R RadixRankPorts.End=>Some RadixPorts.EndKey
 |R(RadixRankPorts.Bit b)=>Some(RadixPorts.Digit b)
 |SortOp RadixPorts.EmptyTree=>Some RadixPorts.EmptyTree
 |SortOp(RadixPorts.PairOut a b)=>Some(RadixPorts.PairOut a b)
 |_=>None end.
Definition positive s := match s with SortOp s=>RadixPorts.positive s|R s=>RadixRankPorts.positive s|Seen _ _|Saved _|Value _=>true|_=>false end.
Definition arity s := match s with SortOp s=>RadixPorts.aux s|R s=>RadixRankPorts.arity s|Value _|Raise|Lower _=>1|_=>2 end.
Definition table (p n:symbol) : option(graph symbol nat) :=match p,n with
 |R p,R n=>option_map (place R) (RadixRankPorts.table p n)
 |R(RadixRankPorts.Lane d),Raise=>Some(equation(var 1)(node(Take d)[var 0;var 2]))
 |R(RadixRankPorts.Bit b),Take d=>Some(equation(node(Value b)[node(Seen d b)[var 1;var 0]])(var 2))
 |R RadixRankPorts.End,Take d=>Some(equation(node(Value false)[node(Seen d false)[var 0;node(R RadixRankPorts.End)[]]])(var 1))
 |R(RadixRankPorts.Branch false false false),Raise=>Some(fresh(beside
    (equation(var(Some 0))(node Raise[node(First true)[var None;var(Some 2)]]))
    (equation(var(Some 1))(node Raise[var None]))))
 |Seen d b,Lower next=>Some(equation(node(Value false)[node(R(RadixRankPorts.Lane (d || difference b next)))[var 0;var 1]])(var 2))
 |Saved b,Lower next=>Some(fresh(beside
    (equation(var(Some 0))(node(Lower(Some b))[node(First false)[var None;var(Some 2)]]))
    (equation(var(Some 1))(node(Lower next)[var None]))))
 |Value b,First m=>Some(equation(var 1)(node(Second m b)[var 0;var 2]))
 |Value y,Second true x=>Some(equation(node(Value x)[node(Saved y)[var 1;var 0]])(var 2))
 |Value y,Second false x=>Some(equation(node(Value false)[node(R(RadixRankPorts.Branch false false false))[var 1;var 0]])(var 2))
 |R(RadixRankPorts.Bit _),Iterate=>Some(equation(var 1)(node Raise[node StartDown[var 0;var 2]]))
 |R RadixRankPorts.End,Iterate=>Some(equation(var 0)(var 1))
 |Value _,StartDown=>Some(equation(var 0)(node(Lower None)[node Resume[var 1;var 2]]))
 |Value _,Resume=>Some(equation(var 1)(node Iterate[var 0;var 2]))
 |p,SortOp n=>match sort_view p with Some s=>option_map(place sort_label)(RadixPorts.table s n)|None=>None end
 |R(RadixRankPorts.Lane b),StartKeys=>Some(equation(var 2)(node Iterate[node(R(RadixRankPorts.Lane b))[var 0;var 1];var 3]))
 |R(RadixRankPorts.Branch a b c),StartKeys=>Some(equation(var 2)(node Iterate[node(R(RadixRankPorts.Branch a b c))[var 0;var 1];var 3]))
 |R(RadixRankPorts.Lane b),StartRank=>Some(equation(var 2)(node(R RadixRankPorts.Loop)[node(R(RadixRankPorts.Lane b))[var 0;var 1];var 3]))
 |R(RadixRankPorts.Branch a b c),StartRank=>Some(equation(var 2)(node(R RadixRankPorts.Loop)[node(R(RadixRankPorts.Branch a b c))[var 0;var 1];var 3]))
 |_,_=>None end.
Definition checked p n := match table p n with None=>true|Some g=>
 positive p && negb(positive n) && conserved(free_names g)(seq 0 (arity p+arity n)) &&
 bound_ok g && graph_arity arity g && (size g<=?4) end.
Lemma table_checked p n : checked p n=true.
Proof.
 destruct p as [p| | | | | | | | | | | |p| |],n as [n| | | | | | | | | | | |n| |];
 try destruct p;try destruct n;try reflexivity;
 repeat match goal with m:RadixRankPorts.mode |- _=>destruct m|k:RadixRankPorts.frame |- _=>destruct k
  |s:option bool |- _=>destruct s|b:bool |- _=>destruct b end;reflexivity.
Qed.
Theorem signature : rules_well_formed positive arity table 4.
Proof.
 intros p n rhs T;pose proof(table_checked p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok.
Qed.

Fixpoint bytes bs : literal symbol :=match bs with []=>Atom(R RadixRankPorts.End)[]|b::tl=>Atom(R(RadixRankPorts.Bit b))[bytes tl] end.
Fixpoint base (t:rope row) := match t with
 |Leaf(d,bs)=>Atom(R(RadixRankPorts.Lane d))[bytes [];bytes bs]
 |Fork l r=>Atom(R(RadixRankPorts.Branch false false false))[base l;base r] end.
Fixpoint middle t := match t with
 |tip d b bs=>Atom(Seen d b)[bytes [];bytes bs]
 |fork b l r=>Atom(Saved b)[middle l;middle r] end.
Inductive request := up_req (t:rope row)|read_req (d:bool)(bs:list bool)|down_req (p:option bool)(t:marked).
Definition data q:=match q with up_req t=>base t|read_req d bs=>bytes bs|down_req p t=>middle t end.
Definition hd_form q:=match q with up_req _=>Form Raise []|read_req d _=>Form(Take d)[bytes []]|down_req p _=>Form(Lower p)[] end.
Definition V:=(bool*literal symbol)%type.
Definition ret (v:V):=Atom(Value(fst v))[snd v].
Definition first m:=Form(First m)[].
Definition second m (v:V):=Form(Second m (fst v))[snd v].
Definition visit q : action request bool V := match q with
 |up_req(Leaf(d,bs))=>Again(read_req d bs)
 |read_req d bs=>let b:=hd false bs in Emit(b,middle(tip d b (tl bs)))
 |up_req(Fork l r)=>ForkJobs true (up_req l)(up_req r)
 |down_req p (tip d b bs)=>Emit(false,base(Leaf(d || difference b p,bs)))
 |down_req p (fork b l r)=>ForkJobs false (down_req (Some b) l)(down_req p r)
 end.
Definition join (m:bool)(x y:V):V :=if m then (fst x,Atom(Saved(fst y))[snd x;snd y])
 else (false,Atom(R(RadixRankPorts.Branch false false false))[snd x;snd y]).
Local Abbreviation drawing := (draw data hd_form ret first second).
Definition value_up t := (fst(RadixAdjacent.up t),middle(snd(RadixAdjacent.up t))).
Lemma entered (A:Set) q (out:term symbol A) :
 let '(u,w):=advance visit q in stage positive table (drawing(Job q)out) w (drawing u out).
Proof.
 destruct q as [[[d bs]|l r]|d [|b bs]|p [d b bs|c l r]];apply edge;cbn [advance visit drawing draw data hd_form ret
 first second agent kind stored option_map base middle bytes material fst snd map List.app encounter table positive sub_graph sub_term load RAMPortGraph.up nth];
 unfold raise;rewrite ?sub_material;reflexivity.
Qed.
Lemma left_done (A:Set) k v (r o:term symbol A) :
 encounter positive table (material (ret v)) (agent (first k)[r;o]) = Some(equation r (agent(second k v)[o])).
Proof. destruct v;reflexivity. Qed.
Lemma joined (A:Set) k x y (o:term symbol A) :
 encounter positive table (material(ret y))(agent(second k x)[o]) = Some(drawing(Returned(join k x y))o).
Proof. destruct k,x,y;reflexivity. Qed.
Lemma trace {A:Set} q d w val (o:term symbol A) : finishes visit join (Job q) d w val ->
 RAMPortTrace.path positive table (drawing(Job q)o) d w (drawing(Returned val)o).
Proof. eapply (@port_trace _ _ _ _ positive table data hd_form ret first second visit join entered left_done joined). Qed.
Lemma up_run t : exists d,
 finishes visit join (Job(up_req t)) d (5*RadixPartition.leaves t-3) (value_up t) /\ d<=3*RadixPartition.height t+2.
Proof.
 induction t as [[k bs]|l L r R].
 - exists 2;split;[eapply again_run;[reflexivity|apply emit_run;reflexivity]|cbn;lia].
 - destruct L as [a [L D]],R as [b [R E]].
   destruct (@fork_run _ _ _ visit join (up_req(Fork l r)) _ _ _ _ _ _ _ _ _ eq_refl L R) as [d [Run Span]].
   assert (K:forall t:rope row,0<RadixPartition.leaves t) by (induction t;cbn;lia).
   exists d;split;[|cbn;lia]. replace (5*RadixPartition.leaves(Fork l r)-3)
    with (1+(5*RadixPartition.leaves l-3+(5*RadixPartition.leaves r-3)+2)) by (cbn;pose proof(K l);pose proof(K r);lia).
   replace (value_up (Fork l r)) with (join true (value_up l)(value_up r));
   [assumption|unfold value_up;cbn [RadixAdjacent.up];destruct (RadixAdjacent.up l),(RadixAdjacent.up r);reflexivity].
Qed.
Fixpoint count t :=match t with tip _ _ _=>1|fork _ l r=>count l+count r end.
Fixpoint depth t :=match t with tip _ _ _=>0|fork _ l r=>S(Nat.max (depth l)(depth r)) end.
Lemma down_run t : forall p, exists d,
 finishes visit join (Job(down_req p t)) d (4*count t-3) (false,base(RadixAdjacent.down p t)) /\ d<=3*depth t+1.
Proof.
 induction t as [flag b bs|next l L r R];intro p.
 - exists 1;split;[apply emit_run;reflexivity|cbn;lia].
 - destruct (L(Some next)) as [a [LL D]],(R p) as [b [RR E]].
   destruct (@fork_run _ _ _ visit join (down_req p (fork next l r)) _ _ _ _ _ _ _ _ _ eq_refl LL RR) as [d [Run Span]].
   assert (K:forall t,0<count t) by (induction t;cbn;lia).
   exists d;split;[|cbn;lia]. replace (4*count(fork next l r)-3)
    with (1+(4*count l-3+(4*count r-3)+2)) by (cbn;pose proof(K l);pose proof(K r);lia).
   exact Run.
Qed.
Lemma shape t : let u:=snd(RadixAdjacent.up t) in count u=RadixPartition.leaves t /\ depth u=RadixPartition.height t.
Proof. induction t as [[x bs]|l L r R];[split;reflexivity|].
 cbn [RadixAdjacent.up];destruct (RadixAdjacent.up l),(RadixAdjacent.up r);cbn [snd count depth RadixPartition.leaves RadixPartition.height] in *;intuition congruence.
Qed.

Definition input {A:Set} w t (o:term symbol A) :=
 equation (material(bytes(repeat false w))) (node Iterate [material(base t);o]).
Definition output {A:Set} t (o:term symbol A) := equation(material(base t))o.
Definition digit_cost k := (5*k-3)+(4*k-3)+3.

Lemma one_digit w t (A:Set) (o:term symbol A) : exists d,
 RAMPortTrace.path positive table (input (S w) t o) d (digit_cost(RadixPartition.leaves t))
    (input w (RadixAdjacent.pass t) o) /\ d<=6*RadixPartition.height t+6.
Proof.
 set (rest:=@material symbol A (bytes(repeat false w))).
 set (next:=node StartDown [rest;o]).
 set (back:=node Resume [rest;o]).
 destruct (up_run t) as [u [U Du]];pose proof (trace next U) as Top.
 destruct (RadixAdjacent.up t) as [b work] eqn:E.
 unfold value_up in Top;rewrite E in Top.
 destruct (down_run work None) as [v [V Dv]];pose proof (trace back V) as Bot.
 pose proof (shape t) as Sh;rewrite E in Sh;cbn [snd] in Sh;destruct Sh as [K H].
 rewrite K in Bot;rewrite H in Dv.
 exists (1+(u+(1+(v+1))));split;[|lia].
 unfold digit_cost;replace (5*RadixPartition.leaves t-3+(4*RadixPartition.leaves t-3)+3)
   with (1+((5*RadixPartition.leaves t-3)+(1+((4*RadixPartition.leaves t-3)+1)))) by lia.
 eapply RAMPortTrace.link;[apply RAMPortTrace.one,firing;reflexivity|].
 eapply RAMPortTrace.link;[exact Top|]. eapply RAMPortTrace.link;[apply RAMPortTrace.one,firing;reflexivity|].
 eapply RAMPortTrace.link;[exact Bot|];apply RAMPortTrace.one,firing;unfold RadixAdjacent.pass;rewrite E;reflexivity.
Qed.

Theorem key_execution w t (A:Set) (o:term symbol A) : exists d,
 RAMPortTrace.path positive table (input w t o) d (w*digit_cost(RadixPartition.leaves t)+1)
   (output (Nat.iter w RadixAdjacent.pass t) o) /\ d<=1+w*(6*RadixPartition.height t+6).
Proof.
 revert t;induction w as [|w IH];intro t.
 - exists 1;split;[apply RAMPortTrace.one,firing;reflexivity|lia].
 - destruct (one_digit w t o) as [d [Run D]],(IH (RadixAdjacent.pass t)) as [e [Tail E]].
   destruct (step_shape t) as [K H];rewrite K in Tail;rewrite H in E.
   exists (d+e);split;[|rewrite Nat.mul_succ_l;lia].
   rewrite Nat.iter_succ_r,Nat.mul_succ_l;replace (w*digit_cost(RadixPartition.leaves t)+digit_cost(RadixPartition.leaves t)+1)
     with (digit_cost(RadixPartition.leaves t)+(w*digit_cost(RadixPartition.leaves t)+1)) by lia.
   eapply RAMPortTrace.link;eassumption.
Qed.
Print Assumptions signature.
Print Assumptions key_execution.
