From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit NetEnv NetProgram NetStore NetInput NetSourceCommand
 NetSourceSchedule PRAMState PRAMSourceTape PRAMPatternRules PRAMCodePattern RAMSourceContexts RAMSourceBankRules.
Import ListNotations.
Definition reading p t b:=packed 0 [p;t;b].
Definition writing t b x:=packed 1 [t;b;x].
Definition folding p b t:=packed 2 [p;b;t].
Definition done p c:=packed 3 [p;c].
Inductive site:=read_command|end_tape|put_command|fold_code|end_fold.
Definition row r:patch:=let a:=Wire 0 in let b:=Wire 1 in let c:=Wire 2 in let d:=Wire 3 in match r with
 |read_command=>(reading a(Cell b c)d,writing c d(packed 0[b;a]))
 |end_tape=>(reading a Nil b,folding a b(encode(Op Identity)))
 |put_command=>(writing a b(packed 5[c;d]),reading c a(Cell d b))
 |fold_code=>(folding a(Cell b c)d,folding a c(Cell b d))|end_fold=>(folding a Nil b,done a b)end.
Definition own:=map row [read_command;end_tape;put_command;fold_code;end_fold].
Definition stock command_sites:=own++map(wrap 1 2)command_sites.
Lemma member c r:In(row r)(stock c).
Proof. apply in_or_app;left;apply in_map;destruct r;cbn;tauto. Qed.
Lemma linear_row r:linear(row r).
Proof. destruct r;split;cbn;try apply Permutation_refl;try solve[repeat constructor;cbn;intuition congruence];
 apply NoDup_Permutation;try solve[repeat constructor;cbn;intuition congruence];cbn;intuition congruence.
Qed.
Lemma static c:Forall linear c->Forall linear(stock c).
Proof. intro F;apply Forall_app;split;apply Forall_map,Forall_forall;[intros;apply linear_row|intros;eapply wrapped_linear;rewrite Forall_forall in F;auto]. Qed.
Definition command_bound command_sites:=forall ports c w,destination c<ports->exists n,
 path command_sites(packed 0[command_node c;port_node ports])n(packed 5[port_node ports;encode(NetStore.command_code ports w c)]) /\n<=NetSourceCommand.fee ports c.
Section Generate.
Variable (csites:list patch).
Hypothesis program:command_bound csites.
Local Notation run:=(path (stock csites)).
Ltac use_site r env:=eapply fire;[exact(member csites r)|exists env;split;reflexivity|].
Lemma command n c w ps back tl:destination c<n->ps=port_node n->exists v,
 run(reading ps(Cell(command_node c)tl)back)v(reading ps tl(Cell(encode(NetStore.command_code n w c))back)) /\v<=2+NetSourceCommand.fee n c.
Proof.
 intros D ->;destruct(program _ _ w D)as [a [P A]].
 pose proof(wrapped_path _ _ _ _ P 1 [tl;back])as Mid.
 exists(S(a+1));split;[|lia].
 use_site read_command [port_node n;command_node c;tl;back];eapply joined.
 - eapply lift_path;[exact Mid|intros t T;apply in_or_app;auto].
 - use_site put_command [tl;back;port_node n;encode(NetStore.command_code n w c)];constructor.
Qed.
Lemma scanning n cs w:Forall(fun c=>destination c<n)cs->forall back,exists v,
 run(reading(port_node n)(commands cs)(code_list back))v
 (reading(port_node n)Nil(code_list(rev(map(NetStore.command_code n w)cs)++back))) /\v<=cost n cs.
Proof.
 induction 1 as [|c tl Fit Valid IH];intros b;[exists 0;split;constructor|].
 destruct(command n c w(port_node n)(code_list b)(commands tl)Fit eq_refl)as [i [Go I]].
 destruct(IH(NetStore.command_code n w c::b))as [j [End J]];exists(i+j);split;[|cbn [cost];lia].
 cbn [map rev];rewrite <-app_assoc;cbn [List.app];eapply joined;[exact Go|exact End].
Qed.
Lemma folding_all xs:forall ps pc,run(folding ps(code_list(rev xs))(encode pc))(S(length xs))
 (done ps(encode(fold_right Seq pc xs))).
Proof.
 induction xs using rev_ind;intros ps pc;[use_site end_fold [ps;encode pc];constructor|].
 rewrite rev_app_distr,fold_right_app,length_app;cbn [rev length fold_right List.app];
 replace(S(length xs+1))with(S(S(length xs)))by lia.
 use_site fold_code [ps;encode x;code_list(rev xs);encode pc];exact (IHxs ps (Seq x pc)).
Qed.
Theorem schedule_generated ports cs w:Forall(fun c=>destination c<ports)cs->exists n,
 run(reading(port_node ports)(commands cs)Nil)n(done(port_node ports)(encode(NetStore.schedule ports w cs))) /\
 n<=cost ports cs+length cs+2.
Proof.
 intro Valid;destruct(scanning _ _ w Valid [])as [v [Go V]];rewrite app_nil_r in Go;
 pose proof(folding_all(map(NetStore.command_code ports w)cs)(port_node ports)(Op Identity))as E;
 rewrite length_map,NetSourceSchedule.packed in E;exists(v+S(S(length cs)));split;[|lia].
 eapply joined;[exact Go|];use_site end_tape [port_node ports;code_list(rev(map(NetStore.command_code ports w)cs))];exact E.
Qed.
End Generate.
