From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts
 RadixScan RadixReplyTraversal RadixReplyMachine RadixReplyPorts RadixReplyCollect.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Fixpoint commands (ps:list field):lit:=match ps with []=>Atom(Cmd End)[]
 |p::tl=>Atom(Cmd(Op p))[commands tl] end.
Definition computing {A:Set} ps t (o:term symbol A):=
 equation(material(commands ps))(node(Cmd Loop)[material(RadixReplyPorts.bank t);o]).
Definition final ps t := fold_left(fun t p=>sweep p t)ps t.
Lemma final_shape ps : forall t, high(final ps t)=high t /\ count(final ps t)=count t.
Proof. induction ps as [|p ps IH];intro t;[split;reflexivity|]. change (high(final ps (sweep p t))=high t /\ count(final ps (sweep p t))=count t);destruct (IH(sweep p t)),(sweep_shape p t);split;congruence. Qed.
Lemma run_one {A:Set} p ps t (o:term symbol A): exists d w,
 RAMPortTrace.path positive table (computing(p::ps)t o) d w (computing ps (sweep p t) o) /\
 d<=6*high t+7 /\ w<=10*count t.
Proof.
 destruct (visit_exec t (Up p)) as [d [v [Go [D V]]]].
 set (a:=visit(Up p)t). destruct (visit_exec (snd a) (Down p None))as [e [u [Finish [E U]]]].
 exists(1+(d+(1+(e+(1+0))))),(1+(v+(1+(u+(1+0)))));split.
 - eapply step;[apply firing;reflexivity|].
   eapply link;[exact (RadixReplyPorts.trace (node(Cmd(NextDown p))[material(commands ps);o]) Go)|].
   eapply step;[apply firing;reflexivity|].
   eapply link;[exact (RadixReplyPorts.trace (node(Cmd Next)[material(commands ps);o]) Finish)|].
   eapply step with (u:=computing ps(sweep p t)o);[apply firing;reflexivity|constructor].
 - destruct (visit_shape t (Up p)) as [H C];fold a in H,C;rewrite H in E;rewrite C in U;lia.
Qed.
Lemma many {A:Set} ps t (o:term symbol A) : exists d w,
 RAMPortTrace.path positive table (computing ps t o) d w (computing [] (final ps t) o) /\
 d<=length ps*(6*high t+7) /\ w<=length ps*(10*count t).
Proof.
 revert t;induction ps as [|p ps IH];intro t;[exists 0,0;split;[constructor|cbn;lia]|].
 destruct (run_one p ps t o) as [d [w [X [D W]]]],(IH(sweep p t))as [e [v [Y [E V]]]].
 exists(d+e),(w+v);split;[apply link with(h:=computing ps(sweep p t)o);assumption|].
 destruct(sweep_shape p t) as [H C];rewrite H in E;rewrite C in V;cbn [length Nat.mul];lia.
Qed.

Definition home_sort {A:Set} h input (o:term symbol A):=
 equation (rename Sort (RadixPorts.counter h))(node(Sort RadixPorts.Iterate)[rename Sort (RadixPorts.bucket input);o]).
Definition destination {A:Set} h (o:term symbol A):=node(Cmd ToSort)[rename Sort(RadixPorts.counter h);o].
Definition begin {A:Set} ps t h (o:term symbol A):=
 RadixReplyPorts.drawing(Job(Load t))(node(Cmd Next)[material(commands ps);destination h o]).
Theorem controller {A:Set} ps t h limit (o:term symbol A):
 let u:=final ps (initial t) in Forall (spent limit)(items u) ->
 exists d w, RAMPortTrace.path positive table (begin ps t h o) d w (home_sort h (collect u) o) /\
 d<=6*RadixPartition.height t+limit+9+length ps*(6*RadixPartition.height t+7) /\
 w<=RadixPartition.leaves t*(limit+12)+length ps*(10*RadixPartition.leaves t)+3.
Proof.
 intros u Sp. destruct (load_exec t) as [d [w [Load [D W]]]].
 destruct(many ps (initial t)(destination h o)) as [e [v [Run [E V]]]].
 destruct(collect_exec u Sp) as [dc [wc [Clean [Dc Wc]]]].
 exists(d+(1+(e+(1+(dc+(1+0)))))),(w+(1+(v+(1+(wc+(1+0))))));split.
 - unfold begin. eapply link;[apply RadixReplyPorts.trace,Load|].
   eapply step;[apply firing;reflexivity|]. eapply link;[exact Run|].
   eapply step;[apply firing;reflexivity|]. eapply link;[exact (RadixReplyCollect.trace (destination h o) Clean)|].
   eapply step;[|constructor]. apply firing;destruct (collect u) as [a|];[|reflexivity].
   cbn [RadixReplyCollect.drawing draw reply_lit material encounter positive table destination
        home_sort option_map sub_graph sub_term map load nth List.app RadixPorts.bucket RadixPorts.root
        RadixPorts.get_tree];rewrite tree_sort;reflexivity.
 - destruct(initial_shape t) as [H C],(final_shape ps(initial t)) as [H' C'];fold u in H',C'.
   rewrite H',H in Dc;rewrite C',C in Wc;rewrite H in E;rewrite C in V;split;[lia|nia].
Qed.
Print Assumptions controller.
