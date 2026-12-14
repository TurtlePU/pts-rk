From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit NetEnv NetProgram NetStore NetInput NetSourceCommand
 NetSourceSchedule NetSourceApplication PRAMState PRAMSourceTape PRAMPatternRules PRAMCodePattern RAMSourceContexts RAMSourceScheduleRules.
Import ListNotations.
Definition start_node p e t:=packed 0[p;e;t].
Definition growth p e t g:=packed 1[p;e;t;g].
Definition stages g s:=packed 2[g;s].
Definition first p g c:=packed 3[p;g;c].
Definition more p g i c:=packed 4[p;g;i;c].
Definition ready p:=packed 5[p].
Definition seal_node g i pc:=Cell(encode accept_words)(Cell g(Cell i(Cell pc(encode(Seq(port_data 334)(Op FirstInput)))))).
Lemma seal_value g i c:encode(seal g i c)=seal_node(encode g)(encode i)(encode c).
Proof. reflexivity. Qed.
Inductive site:=boot|double|end_growth|end_schedule|empty|start_fields|field|end_fields.
Definition row r:patch:=let a:=Wire 0 in let b:=Wire 1 in let c:=Wire 2 in let d:=Wire 3 in match r with
 |boot=>(start_node a b c,growth a b c(encode(Op Identity)))
 |double=>(growth a(NetWords.Bit false b)c d,growth a b c(Cell d(encode double_code)))
 |end_growth=>(growth a Nil b c,stages c(reading a b Nil))
 |end_schedule=>(stages a(done b c),first b a c)
 |empty=>(first Nil a b,ready(seal_node a(encode(Op Drop))b))
 |start_fields=>(first(NetWords.Bit false a)b c,more a b(encode(Op Drop))c)
 |field=>(more(NetWords.Bit false a)b c d,more a b(fan_node(encode(load_port 1))c)d)
 |end_fields=>(more Nil a b c,ready(seal_node a(fan_node(encode(load_port 0))b)c))end.
Definition own:=map row [boot;double;end_growth;end_schedule;empty;start_fields;field;end_fields].
Definition stock command_sites:=own++map(wrap 2 1)(RAMSourceScheduleRules.stock command_sites).
Lemma member c r:In(row r)(stock c).
Proof. apply in_or_app;left;apply in_map;destruct r;cbn;tauto. Qed.
Ltac wires_only:=repeat first [rewrite wire_packed|rewrite code_wires|progress cbn [wires flat_map List.app]].
Lemma linear_row r:linear(row r).
Proof.
 destruct r;unfold linear;cbn [row fst snd];unfold start_node,growth,stages,first,more,ready,seal_node,reading,done,fan_node;
 wires_only;split;try apply Permutation_refl;try solve[repeat constructor;cbn;intuition congruence];
 apply NoDup_Permutation;try solve[repeat constructor;cbn;intuition congruence];cbn;intuition congruence.
Qed.
Lemma static c:Forall linear c->Forall linear(stock c).
Proof. intros F;apply Forall_app;split;apply Forall_map,Forall_forall;[intros;apply linear_row|intros;eapply wrapped_linear;pose proof(RAMSourceScheduleRules.static _ F)as S;rewrite Forall_forall in S;auto]. Qed.
Section Generate.
Variable cs:list patch.
Hypothesis commands_exact:command_bound cs.
Local Notation run:=(path (stock cs)).
Ltac install r regs:=eapply fire;[exact(member cs r)|exists regs;split;reflexivity|].
Lemma growing e:forall i p t,run(growth p(port_node e)t(encode(grow i)))e(growth p Nil t(encode(grow(e+i)))).
Proof. induction e;intros i p t;[constructor|];replace(S e+i)with(e+S i)by lia;install double[p;port_node e;t;encode(grow i)];exact(IHe(S i)p t). Qed.
Lemma filling n:forall k g pc,run(more(port_node n)g(encode(empty_ports k))pc)n(more Nil g(encode(empty_ports(n+k)))pc).
Proof. induction n;intros k g pc;[constructor|];replace(S n+k)with(n+S k)by lia;install field[port_node n;g;encode(empty_ports k);pc];exact(IHn(S k)g pc). Qed.
Lemma initialized n g pc:run(first(port_node n)(encode g)(encode pc))(S n)(ready(encode(seal g(input_file n)pc))).
Proof.
 destruct n.
 - install empty[encode g;encode pc];constructor.
 - install start_fields[port_node n;encode g;encode pc].
   pose proof(filling n 0(encode g)(encode pc))as Fill;rewrite Nat.add_0_r in Fill.
   replace(S n)with(n+1)at 1 by lia;eapply joined;[exact Fill|].
   unfold input_file;cbn [seq map pack_fields];rewrite fields_after;install end_fields[encode g;encode(empty_ports n);encode pc];constructor.
Qed.
Theorem generated_application ports extra cmds h w:Forall(fun c=>destination c<ports)cmds->exists n,
 run(start_node(port_node ports)(port_node extra)(commands cmds))n(ready(encode(application ports h extra w cmds 334))) /\
 n<=extra+ports+6+((ports+3)^2+20)*agents(commands cmds).
Proof.
 intro Valid;destruct(RAMSourceScheduleRules.schedule_generated _ commands_exact ports cmds w Valid)as [z [Rows R]].
 pose proof(generation_cost ports cmds)as Sz;pose proof(growing extra 0(port_node ports)(commands cmds))as Grow;rewrite Nat.add_0_r in Grow.
 pose proof(wrapped_path _ _ _ _ Rows 2 [encode(grow extra)])as Wrapped.
 exists(S(extra+S(z+S(S ports))));split;[|lia].
 install boot[port_node ports;port_node extra;commands cmds];eapply joined;[exact Grow|].
 install end_growth[port_node ports;commands cmds;encode(grow extra)];eapply joined.
 - eapply lift_path;[exact Wrapped|intros t T;apply in_or_app;auto].
 - install end_schedule[encode(grow extra);port_node ports;encode(schedule ports w cmds)].
   exact(initialized ports (grow extra)(schedule ports w cmds)).
Qed.
End Generate.
