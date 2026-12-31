From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit NetEnv NetVector NetProgram NetStage NetStore NetSearchTemplate NetSourceProgram NetSourceBanks PRAMProgram PRAMState PRAMSourceTape.
Import ListNotations.
Definition payload a b x y:=pack_fields[Seq a(Op Left);Seq b(Op Left);Seq x(Op Right);Seq y(Op Right)].
Definition shell w p l s:=Seq(fan(Op Identity)(Seq l(Seq initialize_code(Seq(choose_code(Seq(zip_code(project 4)w)(Op(MapOp(Arithmetic Smaller))))p outside)(Op Write)))))s.
Lemma shell_exact ports c w:shell(NetVector.compile 0(Const(width c)))(compile_program 0(lane_program c))
 (payload(project(left_port c))(project(right_port c))(project(left_port c))(project(right_port c)))(store_code ports(destination c))=command_code ports w c.
Proof. unfold shell,payload,command_code,run_stage,stage_code,padded,load,port_data,port_default,outside;rewrite <-(NetSearchTemplate.program_same w);reflexivity. Qed.
Inductive pending:=Word(rest count:tree)|Body(ports l r dst:tree)(w:code).
Inductive state:=Start(raw count:tree)|Parsing(k:pending)(p:NetSourceProgram.state)
 |L(ports l r dst:tree)(w body a x:code)|R(ports r dst:tree)(w body a x b y:code)
 |Fields(w body load:code)(s:NetSourceBanks.state)|Done(count:tree)(result:code).
Definition complete k a:=match k with Word(Cell l(Cell r(Cell d(Cell body Nil))))ps=>Parsing(Body ps l r d a)(Parse Program body End)
 |Body ports l r d w=>L ports l r d w a(Op Left)(Op Left)|_=>Start Nil Nil end.
Definition step s:=match s with
 |Start(Cell w rest)ps=>Parsing(Word rest ps)(NetSourceProgram.Literal w [] End)
 |Parsing k(NetSourceProgram.Done a End)=>complete k a|Parsing k p=>Parsing k(NetSourceProgram.step p)
 |L ps(NetWords.Bit false l)r d w p a x=>L ps l r d w p(Seq(Op Right)a)(Seq(Op Right)x)
 |L ps Nil r d w p a x=>R ps r d w p a x(Op Left)(Op Left)
 |R ps(NetWords.Bit false r)d w p a x b y=>R ps r d w p a x(Seq(Op Right)b)(Seq(Op Right)y)
 |R ps Nil d w p a x b y=>Fields w p(payload a b x y)(Loop ps(Before d)Nil [])
 |Fields w p load(NetSourceBanks.Done ps finished)=>Done ps(shell w p load finished)
 |Fields w p load s=>Fields w p load(NetSourceBanks.step s)|_=>s end.
Inductive steps:state->nat->state->Prop:=idle s:steps s 0 s|next s t n:steps(step s)n t->steps s(S n)t.
Lemma through a n b:steps a n b->forall m c,steps b m c->steps a(n+m)c.
Proof. induction 1;intros;cbn;auto using next. Qed.
Lemma parsed_stable a n t:NetSourceProgram.steps(NetSourceProgram.Done a End)n t->t=NetSourceProgram.Done a End.
Proof. revert t;induction n;intros t T;inversion T;subst;auto. Qed.
Lemma parsed k s n t:NetSourceProgram.steps s n t->forall a,t=NetSourceProgram.Done a End->
 exists m,m<=n /\steps(Parsing k s)m(Parsing k t).
Proof. induction 1 as [s|s t n T IH];intros a E;[exists 0;split;constructor|].
 destruct s as [cat x ctx|x r ctx|b o ctx|p ctx].
 4:destruct ctx;[pose proof(parsed_stable p n t T)as Same;exists 0;split;[lia|rewrite Same;apply idle]|..].
 all:destruct(IH a E)as [m [Bound Go]];exists(S m);split;[lia|apply next;exact Go]. Qed.
Lemma store_stable ps a n t:NetSourceBanks.steps(NetSourceBanks.Done ps a)n t->t=NetSourceBanks.Done ps a.
Proof. revert t;induction n;intros t T;inversion T;subst;auto. Qed.
Lemma stored w p l s n t:NetSourceBanks.steps s n t->forall ps a,t=NetSourceBanks.Done ps a->
 exists m,m<=n /\steps(Fields w p l s)m(Fields w p l t).
Proof. induction 1 as [s|s t n T IH];intros ps a E;[exists 0;split;constructor|].
 destruct s as [v f i b|v f cur out sel back|v b lft|count body].
 all:try solve[pose proof(store_stable count body n t T)as Same;exists 0;split;[lia|rewrite Same;apply idle]].
 all:destruct(IH ps a E)as [m [Bound Go]];exists(S m);split;[lia|apply next;exact Go]. Qed.
Lemma left_ports n:forall k ps r d w p,steps(L ps(port_node n)r d w p(project k)(project k))n
 (L ps Nil r d w p(project(n+k))(project(n+k))).
Proof. induction n;intros;[apply idle|apply next;replace(S n+k)with(n+S k)by lia;apply(IHn(S k))]. Qed.
Lemma right_ports n:forall k ps d w p a x,steps(R ps(port_node n)d w p a x(project k)(project k))n
 (R ps Nil d w p a x(project(n+k))(project(n+k))).
Proof. induction n;intros;[apply idle|apply next;replace(S n+k)with(n+S k)by lia;apply(IHn(S k))]. Qed.
Definition fee ports c:=10+2*length(numeral(width c))+pfee(lane_program c)+left_port c+right_port c+(ports+3)^2.
Theorem emit_command ports c (w:nat):destination c<ports->exists n,steps(Start(command_node c)(port_node ports))n(Done(port_node ports)(command_code ports w c)) /\n<=fee ports c.
Proof. intros Dest;set(ps:=port_node ports);set(l:=left_port c);set(r:=right_port c);set(d:=port_node(destination c));set(p:=lane_program c);
 set(rest:=chain[port_node l;port_node r;d;program_node p]);set(wcode:=literal_site(Op(BroadcastWord(numeral(width c)))));set(pc:=compile_program 0 p).
 destruct(parsed(Word rest ps)_ _ _ (literal_steps(numeral(width c))End)_ eq_refl)as [a [A X]];fold wcode in X;
 destruct(parsed(Body ps(port_node l)(port_node r)d wcode)_ _ _ (NetSourceProgram.program_exact p End)_ eq_refl)as [b [B Y]];fold pc in Y;
 pose proof(left_ports l 0 ps(port_node r)d wcode pc)as J;rewrite Nat.add_0_r in J;
 pose proof(right_ports r 0 ps d wcode pc(project l)(project l))as K;rewrite Nat.add_0_r in K;
 destruct(store_program ports(destination c) Dest)as [u [Store U]];set(load:=payload(project l)(project r)(project l)(project r));
 destruct(stored wcode pc load _ _ _ Store _ _ eq_refl)as [v [V Z]];fold ps d in Z.
 exists(S(a+S(b+S(l+S(r+S(v+1))))));split;[|unfold fee;fold p l r;lia].
 apply next;eapply through;[exact X|apply next;eapply through;[exact Y|apply next;eapply through;[exact J|apply next;eapply through;[exact K|apply next;eapply through;[exact Z|]]]]];
 apply next;rewrite <-(shell_exact ports c w);apply idle. Qed.
