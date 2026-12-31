From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts
 RadixReplyTraversal RadixReplyMachine RadixReplyPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Definition result:=RadixInteraction.bank bits.
Definition reply (x:lane):= (remaining x,valid x::answer x).
Fixpoint collect t : result :=match t with Item x=>if writing x then None else Some(Leaf(reply x))
 | Branch _ l r=>append (collect l)(collect r) end.
Definition merge (_:unit):result->result->result:=@append (cursor bits).
Inductive req:=Start(t:tree)|Discard(xs ys:bits)|DiscardReply(ys:bits).
Definition act (q:req):action req unit result:=match q with
 |Start(Item x)=>if writing x then Again(Discard(remaining x)(answer x)) else Emit(Some(Leaf(reply x)))
 |Start(Branch _ l r)=>ForkJobs tt (Start l)(Start r)
 |Discard [] ys=>Again(DiscardReply ys)|Discard(_::xs) ys=>Again(Discard xs ys)
 |DiscardReply []=>Emit None|DiscardReply(_::ys)=>Again(DiscardReply ys) end.
Lemma discarded xs ys:exists d,finishes act merge (Job(Discard xs ys)) d d None /\ d=length xs+length ys+2.
Proof.
  induction xs as [|x xs [d [X D]]].
  - assert (A:finishes act merge (Job(DiscardReply ys)) (S(length ys)) (S(length ys)) None).
    { induction ys;[apply emit_run;reflexivity|eapply again_run;[reflexivity|exact IHys]]. }
    exists(S(S(length ys)));split;[eapply again_run;[reflexivity|exact A]|cbn;lia].
  - exists(S d);split;[eapply again_run;[reflexivity|exact X]|cbn;lia].
Qed.
Definition spent (limit:nat)(x:lane) := writing x=true -> length(remaining x)+length(answer x)<=limit.
Theorem collect_exec t limit : Forall (spent limit)(items t) ->
 exists d w,finishes act merge (Job(Start t)) d w (collect t) /\ d<=3*high t+limit+3 /\ w+3<=(limit+6)*count t.
Proof.
 induction t as [x|s l L r R];intro C.
 - inversion C as [|? ? X _]. destruct (writing x) eqn:B.
   + destruct(discarded(remaining x)(answer x)) as [d [Go D]];specialize(X B).
     exists(S d),(S d);split;[eapply again_run;[cbn;now rewrite B|cbn [collect];now rewrite B]|cbn;lia].
   + exists 1,1;split;[apply emit_run;cbn [act collect];now rewrite B|cbn;lia].
 - apply Forall_app in C as [A B]. destruct(L A)as [dl [wl [GL [D V]]]],(R B)as [dr [wr [GR [E U]]]].
   destruct(@fork_run _ _ _ act merge (Start(Branch s l r)) _ _ _ _ _ _ _ _ _ eq_refl GL GR)as [d [Go Span]].
   exists d,(1+(wl+wr+2));split;[exact Go|cbn [high count];rewrite Nat.mul_add_distr_l;lia].
Qed.
Fixpoint output_tree(t:rope(cursor bits)):lit:=match t with Leaf(k,v)=>Atom(Sort RadixPorts.Single)[word k;word v]
 |RadixPartition.Fork l r=>Atom(Sort RadixPorts.Branch)[output_tree l;output_tree r] end.
Definition reply_lit(v:result):lit:=match v with None=>Atom(Cmd(Collected false))[]
 | Some t=>Atom(Cmd(Collected true))[output_tree t] end.
Definition focus q:=match q with Start t=>RadixReplyPorts.bank t|Discard xs _=>word xs|DiscardReply ys=>word ys end.
Definition handler q:=match q with Start _=>Form(Cmd Clean)[]|Discard _ ys=>Form(Cmd DropInput)[word ys]
 |DiscardReply _=>Form(Cmd DropAcc)[] end.
Definition first (_:unit):=Form(Cmd PFirst)[].
Definition second (_:unit)(v:result):=match v with None=>Form(Cmd(PSecond false))[]
 |Some t=>Form(Cmd(PSecond true))[output_tree t] end.
Definition drawing {A:Set}:=@draw req unit result symbol focus handler reply_lit first second A.
Lemma entered {A:Set} q (o:term symbol A):let '(u,w):=advance act q in stage positive table (drawing(Job q)o) w (drawing u o).
Proof.
 destruct q as [[[w ok b xs ys]|s l r]|[|b xs] ys|[|b ys]];try (destruct w;apply edge;reflexivity);try (apply edge;reflexivity).
 apply edge;cbn [drawing draw focus handler advance act RadixReplyPorts.bank material encounter positive table
 launch_fork agent first kind stored map List.app load nth option_map sub_graph sub_term up];rewrite !raised_literal;reflexivity.
Qed.
Theorem trace {A:Set} q d w v (o:term symbol A):finishes act merge (Job q) d w v ->
 RAMPortTrace.path positive table (drawing(Job q)o) d w (drawing(Returned v)o).
Proof. apply RadixReplyTraversal.port_trace.
 - intros;apply entered.
 - intros ? [] [t|];reflexivity.
 - intros ? [] [s|] [t|];reflexivity.
Qed.
Lemma word_sort {A:Set} bs:material (@word bs)=rename Sort (@RadixPorts.bits A bs).
Proof. induction bs;cbn;congruence. Qed.
Lemma tree_sort {A:Set} t:material(output_tree t)=rename Sort (@RadixPorts.tree A t).
Proof. induction t as [[k x]|l L r R];cbn [output_tree RadixPorts.tree fork_term rename map material];rewrite ?word_sort,?L,?R;reflexivity. Qed.
Lemma pruned_height t:opt_height(collect t)<=high t.
Proof.
 induction t;[destruct(writing x) eqn:H;cbn [collect];rewrite H;cbn;lia|].
 cbn [high collect];eapply Nat.le_trans;[apply append_height|];lia.
Qed.
Lemma pruned_count t:opt_leaves(collect t)<=count t.
Proof.
 induction t;[destruct(writing x) eqn:H;cbn [collect];rewrite H;cbn;lia|].
 cbn [count collect];rewrite append_leaves;lia.
Qed.
Lemma collects t:opt_contents(collect t)=map reply(filter(fun x=>negb(writing x))(items t)).
Proof. induction t;cbn [collect items filter];[destruct(writing x);reflexivity|].
 rewrite append_contents,filter_app,map_app,IHt1,IHt2;reflexivity.
Qed.
Print Assumptions collect_exec.
Print Assumptions trace.
