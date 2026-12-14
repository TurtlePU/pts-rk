From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit NetEnv NetVector NetProgram NetStage NetStore NetInput NetSourceCommand NetSourceProgram NetSourceBanks PRAMProgram PRAMState PRAMSourceTape.
Import ListNotations.
Inductive state:=Read(count tape:tree)(back:list code)|Writing(tail:tree)(back:list code)(s:NetSourceCommand.state)
 |Fold(ports:tree)(back:list code)(tail:code)|Done(ports:tree)(code:code).
Definition step s:=match s with
 |Read ps(Cell c tl)back=>Writing tl back(NetSourceCommand.Start c ps)|Read ps Nil back=>Fold ps back(Op Identity)
 |Writing tl back(NetSourceCommand.Done ps p)=>Read ps tl(p::back)|Writing tl back s=>Writing tl back(NetSourceCommand.step s)
 |Fold ps(p::tl)acc=>Fold ps tl(Seq p acc)|Fold ps [] acc=>Done ps acc|_=>s end.
Inductive steps:state->nat->state->Prop:=idle s:steps s 0 s|next s t n:steps(step s)n t->steps s(S n)t.
Lemma through a n b:steps a n b->forall m c,steps b m c->steps a(n+m)c.
Proof. induction 1;intros;cbn;auto using next. Qed.
Lemma terminal p c n s:NetSourceCommand.steps(NetSourceCommand.Done p c)n s->s=NetSourceCommand.Done p c.
Proof. revert s;induction n;intros s E;inversion E;subst;auto. Qed.
Lemma wrap tl back s n t:NetSourceCommand.steps s n t->forall ps c,t=NetSourceCommand.Done ps c->
 exists m,m<=n /\steps(Writing tl back s)m(Writing tl back t).
Proof. induction 1 as [s|s t n E IH];intros ps c T;[exists 0;split;constructor|].
 destruct s as [x y|site inner|ps0 l r d a b x y|ps0 r d a b x y e e0|a b load fields|count result0].
 6:pose proof(terminal count result0 n t E)as Same;exists 0;split;[lia|rewrite Same;constructor].
 all:destruct(IH ps c T)as [m [Bound Go]];exists(S m);split;[lia|apply next;exact Go]. Qed.
Fixpoint cost ports cs:=match cs with []=>0|c::tl=>2+NetSourceCommand.fee ports c+cost ports tl end.
Lemma generate ports cs w:Forall(fun c=>PRAMState.destination c<ports)cs->forall back,exists n,n<=cost ports cs /\
 steps(Read(port_node ports)(commands cs)back)n(Read(port_node ports)Nil(rev(map(command_code ports w)cs)++back)).
Proof. induction 1 as [|c tl D F IH];intros back;[exists 0;split;constructor|].
 destruct(emit_command ports c w D)as [v [Go V]];destruct(wrap(commands tl)back _ _ _ Go _ _ eq_refl)as [r [RV Run]];
 destruct(IH(command_code ports w c::back))as [z [Z Tail]];exists(S(r+S z));split;[cbn[cost];lia|].
 cbn [map rev];rewrite <-app_assoc;cbn [List.app];apply next;eapply through;[exact Run|apply next;exact Tail]. Qed.
Lemma folded xs:forall ps out,steps(Fold ps(rev xs)out)(S(length xs))(Done ps(fold_right Seq out xs)).
Proof. induction xs using rev_ind;intros;[apply next,idle|rewrite rev_app_distr,fold_right_app,length_app;cbn [rev length fold_right List.app];replace(S(length xs+1))with(S(S(length xs)))by lia;apply next,IHxs]. Qed.
Lemma packed ports w cs:fold_right Seq(Op Identity)(map(command_code ports w)cs)=schedule ports w cs.
Proof. induction cs;cbn [schedule map fold_right];congruence. Qed.
Theorem schedule_generated ports cs w:Forall(fun c=>PRAMState.destination c<ports)cs->exists n,
 steps(Read(port_node ports)(commands cs)[])n(Done(port_node ports)(schedule ports w cs)) /\n<=cost ports cs+length cs+2.
Proof. intro F;destruct(generate ports cs w F [])as [v [V H]];rewrite app_nil_r in H;pose proof(folded(map(command_code ports w)cs)(port_node ports)(Op Identity))as T;
 rewrite length_map,packed in T;exists(v+S(S(length cs)));split;[eapply through;[exact H|now apply next]|lia]. Qed.
Lemma unary_agents p:agents(port_node p)=S p.
Proof. induction p;cbn [port_node agents];lia. Qed.
Lemma cost_one ports c:NetSourceCommand.fee ports c<=5*agents(command_node c)+(ports+3)^2+10.
Proof. unfold NetSourceCommand.fee,command_node;cbn [chain agents];unfold nat_word;rewrite NetSourceProgram.stream_agents,!unary_agents;pose proof(NetSourceProgram.program_cost(lane_program c));lia. Qed.
Lemma generation_cost ports cs:cost ports cs+length cs+2<=((ports+3)^2+20)*agents(commands cs).
Proof. induction cs;[cbn [cost commands map chain agents length];lia|].
 change(2+NetSourceCommand.fee ports a+cost ports cs+S(length cs)+2<=((ports+3)^2+20)*S(agents(command_node a)+agents(commands cs)));
 pose proof(cost_one ports a);rewrite Nat.mul_succ_r,Nat.mul_add_distr_l;nia. Qed.
