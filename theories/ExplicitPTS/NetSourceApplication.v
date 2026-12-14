From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetEnv NetProgram NetStore NetInput NetSourceSchedule PRAMState PRAMSourceTape.
Import ListNotations.
Definition application_tail pc:=Seq pc(Seq(port_data 334)(Op FirstInput)).
Definition seal g initial pc:=Seq accept_words(Seq g(Seq initial(application_tail pc))).
Inductive state:=Start(ports extra tape:tree)|Grow(ps rest tape:tree)(p:code)|Stages(g:code)(s:NetSourceSchedule.state)
 |First(ps:tree)(g pc:code)|More(ps:tree)(g init pc:code)|Ready(result:code).
Definition step s:=match s with
 |Start ps extra tape=>Grow ps extra tape(Op Identity)
 |Grow ps(Bit false j)tape g=>Grow ps j tape(Seq g double_code)
 |Grow ps Nil tape g=>Stages g(NetSourceSchedule.Read ps tape [])
 |Stages g(NetSourceSchedule.Done ps pc)=>First ps g pc|Stages g t=>Stages g(NetSourceSchedule.step t)
 |First Nil g pc=>Ready(seal g(Op Drop)pc)|First(Bit false ps)g pc=>More ps g(Op Drop)pc
 |More(Bit false ps)g init pc=>More ps g(fan(load_port 1)init)pc|More Nil g init pc=>Ready(seal g(fan(load_port 0)init)pc)
 |_=>s end.
Inductive steps:state->nat->state->Prop:=idle s:steps s 0 s|next s t n:steps(step s)n t->steps s(S n)t.
Lemma through a n b:steps a n b->forall m c,steps b m c->steps a(n+m)c.
Proof. induction 1;intros;cbn;auto using next. Qed.
Lemma grown e:forall i ps tape,steps(Grow ps(port_node e)tape(grow i))e(Grow ps Nil tape(grow(e+i))).
Proof. induction e;intros;[apply idle|apply next;replace(S e+i)with(e+S i)by lia;apply(IHe(S i))]. Qed.
Lemma stable p c n s:NetSourceSchedule.steps(NetSourceSchedule.Done p c)n s->s=NetSourceSchedule.Done p c.
Proof. revert s;induction n;intros s E;inversion E;subst;auto. Qed.
Lemma assembled g s n t:NetSourceSchedule.steps s n t->forall ps c,t=NetSourceSchedule.Done ps c->
 exists m,m<=n /\steps(Stages g s)m(Stages g t).
Proof. induction 1 as [s|s t n E IH];intros ps c T;[exists 0;split;constructor|].
 destruct s as [p f b|f b x|p b c0|p c0].
 4:pose proof(stable p c0 n t E)as Same;exists 0;split;[lia|rewrite Same;constructor].
 all:destruct(IH ps c T)as [m [Bound Go]];exists(S m);split;[lia|apply next;exact Go]. Qed.
Fixpoint empty_ports n:=match n with 0=>Op Drop|S k=>fan(load_port 1)(empty_ports k)end.
Lemma fields_after n:forall k,pack_fields(map load_port(seq(S k)n))=empty_ports n.
Proof. induction n;intros;[reflexivity|cbn [seq map pack_fields empty_ports];rewrite IHn;reflexivity]. Qed.
Lemma filled n:forall k g pc,steps(More(port_node n)g(empty_ports k)pc)n(More Nil g(empty_ports(n+k))pc).
Proof. induction n;intros;[apply idle|apply next;replace(S n+k)with(n+S k)by lia;apply(IHn(S k))]. Qed.
Lemma init_file n g pc:steps(First(port_node n)g pc)(S n)(Ready(seal g(input_file n)pc)).
Proof. destruct n;[apply next,idle|]. pose proof(filled n 0 g pc)as T;rewrite Nat.add_0_r in T;apply next;change(steps(More(port_node n)g(empty_ports 0)pc)(S n)(Ready(seal g(input_file(S n))pc)));replace(S n)with(n+1)at 1 by lia;eapply through;[exact T|].
 unfold input_file;cbn [seq map pack_fields];rewrite fields_after;apply next,idle. Qed.
Theorem generated_application ports extra cs h w:Forall(fun c=>destination c<ports)cs->exists n,
 steps(Start(port_node ports)(port_node extra)(commands cs))n(Ready(application ports h extra w cs 334)) /\n<=extra+ports+6+((ports+3)^2+20)*agents(commands cs).
Proof. intro F;destruct(schedule_generated ports cs w F)as [v [Go V]];pose proof(generation_cost ports cs)as Fee;
 destruct(assembled(grow extra)_ _ _ Go _ _ eq_refl)as [u [U Sch]];pose proof(grown extra 0 (port_node ports)(commands cs))as Size;rewrite Nat.add_0_r in Size;
 exists(S(extra+S(u+S(S ports))));split;[|lia];apply next;eapply through;[exact Size|apply next;eapply through;[exact Sch|apply next;apply init_file]]. Qed.
