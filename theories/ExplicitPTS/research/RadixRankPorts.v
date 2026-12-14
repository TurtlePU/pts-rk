From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixRankBits RadixReplyTraversal.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Inductive mode := Sum | Prefix (p:bool).
Inductive frame := SumJoin (sum offset:bool) | PrefixJoin (sum offset left:bool).
Definition saved m c o a := match m with Sum=>SumJoin c o |Prefix p=>PrefixJoin c (carry p a o) a end.
Definition right_mode m o a := match m with Sum=>Sum|Prefix p=>Prefix(digit p a o) end.
Definition flags k x y := match k with
 | SumJoin c o=>(digit x y c,(carry x y c,o,x))
 | PrefixJoin c o a=>(false,(c,o,a)) end.
Definition answer (k:frame) (x y:bool*bank(list bool)) :=
 let '(v,(c,o,a)):=flags k (fst x) (fst y) in (v,branch c o a (snd x)(snd y)).
Definition visit (q:mode*bank(list bool)) : action _ frame (bool*bank(list bool)) :=
 let '(m,t):=q in match t with
 | lane b bs x=>match m with
    |Sum=>Emit(b,lane false bs x) |Prefix p=>Emit(false,lane b (p::bs) x) end
 | branch c o a l r=>ForkJobs (saved m c o a) (m,l) (right_mode m o a,r) end.
Definition sweep_value m (t:bank(list bool)) :=
 match m with Sum=>up t|Prefix p=>(false,down p t) end.
Fixpoint leaves {A} (t:bank A) :=
 match t with lane _ _ _=>1|branch _ _ _ l r=>leaves l+leaves r end.
Fixpoint height {A} (t:bank A) :=
 match t with lane _ _ _=>0|branch _ _ _ l r=>S(Nat.max (height l)(height r)) end.
Lemma positive_leaves {A} (t:bank A) : 0<leaves t.
Proof. induction t;cbn;lia. Qed.
Lemma cost_of_sweep t : forall m, exists d,
 finishes visit answer (Job(m,t)) d (4*leaves t-3) (sweep_value m t) /\ d<=3*height t+1.
Proof.
 induction t as [b bs x|c o a l L r R];intros m.
 - exists 1;split;[destruct m;apply emit_run;reflexivity|cbn;lia].
 - destruct (L m) as [dl [GoL DL]],(R (right_mode m o a)) as [dr [GoR DR]].
   destruct (@fork_run _ _ _ visit answer (m,branch c o a l r) _ _ _ _ _ _ _ _ _ eq_refl GoL GoR)
     as [d [Run Span]].
   exists d;split.
   + replace (4*leaves(branch c o a l r)-3) with (1+(4*leaves l-3+(4*leaves r-3)+2))
       by (cbn [leaves];pose proof(positive_leaves l);pose proof(positive_leaves r);lia).
     replace (sweep_value m (branch c o a l r)) with (answer (saved m c o a) (sweep_value m l) (sweep_value (right_mode m o a) r)).
     * exact Run.
     * destruct m;cbn [sweep_value up answer flags saved right_mode down];
         destruct (up l),(up r);reflexivity.
   + cbn [height];lia.
Qed.
Lemma sweep_shape {A} (t:bank A) : forall p,
 let u:=snd(up t) in
 leaves u=leaves t /\ height u=height t /\ leaves (down p t)=leaves t /\ height(down p t)=height t.
Proof.
 induction t as [b bs x|c o a l L r R];intro p;[repeat split;reflexivity|].
 cbn [up];destruct (up l),(up r);cbn [snd down leaves height] in *.
 destruct (L p) as [W [X [Y Z]]],(R (digit p a o)) as [V [U [T S]]];now rewrite W,X,Y,Z,V,U,T,S.
Qed.

Inductive symbol :=
 | Lane (b:bool) | Branch (c o a:bool) | Value (b:bool)
 | Run (m:mode) | First (k:frame) | Second (k:frame) (b:bool)
 | End | Bit (b:bool) | Loop | StartDown | Resume.
Definition positive s := match s with Lane _|Branch _ _ _|Value _|End|Bit _=>true|_=>false end.
Definition arity s := match s with
 | Lane _|Branch _ _ _|First _|Second _ _|Loop|StartDown|Resume=>2
 | End=>0 | _=>1 end.

Definition table (p n:symbol) : option (graph symbol nat) :=
 match p,n with
 |Lane b,Run Sum=>Some(equation(node(Value b)[node(Lane false)[var 0;var 1]])(var 2))
 |Lane b,Run(Prefix k)=>Some(equation(node(Value false)[node(Lane b)[node(Bit k)[var 0];var 1]])(var 2))
 |Branch c o a,Run m=>Some(fresh(beside
    (equation(var(Some 0))(node(Run m)[node(First(saved m c o a))[var None;var(Some 2)]]))
    (equation(var(Some 1))(node(Run(right_mode m o a))[var None]))))
 |Value b,First k=>Some(equation(var 1)(node(Second k b)[var 0;var 2]))
 |Value y,Second k x=>let '(v,(c,o,a)):=flags k x y in
    Some(equation(node(Value v)[node(Branch c o a)[var 1;var 0]])(var 2))
 |Bit _,Loop=>Some(equation(var 1)(node(Run Sum)[node StartDown[var 0;var 2]]))
 |End,Loop=>Some(equation(var 0)(var 1))
 |Value _,StartDown=>Some(equation(var 0)(node(Run(Prefix false))[node Resume[var 1;var 2]]))
 |Value _,Resume=>Some(equation(var 1)(node Loop[var 0;var 2]))
 |_,_=>None end.

Definition checked p n := match table p n with None=>true|Some g=>
 positive p && negb(positive n) && conserved(free_names g)(seq 0 (arity p+arity n)) &&
 bound_ok g && graph_arity arity g && (size g<=?4) end.
Lemma table_checked p n : checked p n=true.
Proof.
 destruct p,n;try reflexivity;
 repeat match goal with m:mode |- _=>destruct m|k:frame |- _=>destruct k|b:bool |- _=>destruct b end;reflexivity.
Qed.
Theorem signature : rules_well_formed positive arity table 4.
Proof.
 intros p n rhs T;pose proof(table_checked p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok.
Qed.

Fixpoint bits (bs:list bool) : literal symbol :=
 match bs with []=>Atom End []|b::tl=>Atom(Bit b)[bits tl] end.
Fixpoint tree (t:bank (list bool)) : literal symbol :=
 match t with lane b bs x=>Atom(Lane b)[bits bs;bits x]
 | branch c o a l r=>Atom(Branch c o a)[tree l;tree r] end.
Definition request(q:mode*bank(list bool)):=tree(snd q).
Definition handle(q:mode*bank(list bool)):=Form(Run(fst q))[].
Definition returned(v:bool*bank(list bool)):=Atom(Value(fst v))[tree(snd v)].
Definition first(k:frame):=Form(First k)[].
Definition second(k:frame)(v:bool*bank(list bool)):=Form(Second k (fst v))[tree(snd v)].
Local Abbreviation drawing := (draw request handle returned first second).
Lemma entered (A:Set) q (out:term symbol A) :
 let '(u,w):=advance visit q in stage positive table (drawing(Job q)out) w (drawing u out).
Proof.
 destruct q as [m [b bs x|c o a l r]];destruct m;apply edge;cbn [advance visit drawing draw request handle returned
 first second agent kind stored option_map tree bits material fst snd flags map List.app encounter table positive sub_graph sub_term load RAMPortGraph.up nth saved right_mode];
 unfold raise;rewrite ?sub_material;reflexivity.
Qed.
Lemma left_done (A:Set) k v (r o:term symbol A) :
 encounter positive table (material (returned v)) (agent (first k)[r;o]) =
 Some(equation r (agent(second k v)[o])).
Proof. destruct v;reflexivity. Qed.
Lemma joined (A:Set) k x y (o:term symbol A) :
 encounter positive table (material(returned y))(agent(second k x)[o]) =
 Some(drawing(Returned(answer k x y))o).
Proof. destruct k,x,y;reflexivity. Qed.
Lemma physical_sweep m t (A:Set) (o:term symbol A) : exists d,
 RAMPortTrace.path positive table (drawing(Job(m,t))o) d (4*leaves t-3) (drawing(Returned(sweep_value m t))o) /\
 d<=3*height t+1.
Proof.
 destruct (cost_of_sweep t m) as [d [Run Bound]];exists d;split;[|assumption].
 eapply (@port_trace _ _ _ _ positive table request handle returned first second visit answer entered left_done joined);exact Run.
Qed.

Definition input {A:Set} w t (o:term symbol A) :=
 equation (material(bits(repeat false w))) (node Loop [material(tree t);o]).
Definition output {A:Set} t (o:term symbol A) := equation(material(tree t))o.
Lemma one_digit w t (A:Set) (o:term symbol A) : exists d,
 RAMPortTrace.path positive table (input (S w) t o) d (2*(4*leaves t-3)+3) (input w (pass t) o) /\
 d<=6*height t+5.
Proof.
 set (rest:=@material symbol A (bits(repeat false w))).
 set (next:=node StartDown [rest;o]).
 set (back:=node Resume [rest;o]).
 destruct (physical_sweep Sum t next) as [u [Up U]].
 destruct (up t) as [b work] eqn:E.
 change (RAMPortTrace.path positive table (equation(material(tree t))(node(Run Sum)[next]))
    u (4*leaves t-3) (equation(material(returned (up t)))next)) in Up;rewrite E in Up.
 destruct (physical_sweep (Prefix false) work back) as [v [Down V]].
 change (RAMPortTrace.path positive table (equation(material(tree work))(node(Run(Prefix false))[back]))
   v (4*leaves work-3) (equation(material(returned(false,down false work)))back)) in Down.
 pose proof (sweep_shape t false) as [K [H _]];rewrite E in K,H;cbn [snd] in K,H;rewrite K in Down;rewrite H in V.
 exists (1+(u+(1+(v+1))));split;[|lia].
 replace (2*(4*leaves t-3)+3) with (1+((4*leaves t-3)+(1+((4*leaves t-3)+1)))) by lia.
 eapply RAMPortTrace.link;[apply RAMPortTrace.one,firing;reflexivity|].
 eapply RAMPortTrace.link;[exact Up|]. eapply RAMPortTrace.link;[apply RAMPortTrace.one,firing;reflexivity|].
 eapply RAMPortTrace.link;[exact Down|];apply RAMPortTrace.one,firing;unfold pass;rewrite E;reflexivity.
Qed.
Theorem counter_execution w t (A:Set) (o:term symbol A) : exists d,
 RAMPortTrace.path positive table (input w t o) d (w*(2*(4*leaves t-3)+3)+1)
   (output (Nat.iter w (@pass _) t) o) /\ d<=1+w*(6*height t+5).
Proof.
 revert t;induction w as [|w IH];intro t.
 - exists 1;split;[apply RAMPortTrace.one,firing;reflexivity|lia].
 - destruct (one_digit w t o) as [d [Run D]],(IH (pass t)) as [e [Tail E]].
   destruct (sweep_shape t false) as [K [H _]],(sweep_shape (snd(up t)) false) as [_ [_ [KD HD]]].
   unfold pass in Tail,E;rewrite KD,K in Tail;rewrite HD,H in E. fold (pass t) in Tail.
   exists (d+e);split;[|rewrite Nat.mul_succ_l;lia].
   rewrite Nat.iter_succ_r,Nat.mul_succ_l;replace (w*(2*(4*leaves t-3)+3) + (2*(4*leaves t-3)+3)+1)
     with ((2*(4*leaves t-3)+3)+(w*(2*(4*leaves t-3)+3)+1)) by lia.
   eapply RAMPortTrace.link;eassumption.
Qed.
(** [out] is an inert continuation or a live wire. A scalar prefix digit
    is stored at each row per iteration; the original payload stays on its
    own wire. A nontrivial high digit costs the same as a zero digit. *)
Theorem verified_prefix w (t:rope((list bool)*bool)) (A:Set) (o:term symbol A) :
 exists final d c,
 RAMPortTrace.path positive table (input w (seed t) o) d c (output final o) /\
 RadixRankBits.result final = map (fun '(x,n)=>(x,n mod 2^w)) (prefixes (seq_of t) 0) /\
 c<=1+w*(8*RadixPartition.leaves t) /\ d<=1+w*(6*RadixPartition.height t+5).
Proof.
 destruct (counter_execution w (seed t) o) as [d [Run D]].
 assert (Shape:leaves(seed t)=RadixPartition.leaves t /\ height(seed t)=RadixPartition.height t).
 { clear d Run D;induction t as [[x b]|l [L H] r [R S]];cbn;[split;reflexivity|now rewrite L,R,H,S]. }
 destruct Shape as [K H]. eexists;exists d; eexists;split;[exact Run|];split;[apply prefix_readback|].
 rewrite K;rewrite H in D; pose proof (positive_leaves(seed t));rewrite K in H0;nia.
Qed.
Print Assumptions signature.
Print Assumptions verified_prefix.
