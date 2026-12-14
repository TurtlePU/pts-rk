From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetEnv NetVector NetProgram NetStage NetStore NetSearchTemplate NetSourceProgram NetSourceBanks NetSourceCommand PRAMState PRAMSourceTape PRAMPatternRules PRAMPatternSelection PRAMCodePattern
 PRAMSourceProgramRules PRAMSourceProgramPath RAMSourceBankRules RAMSourceContexts.
Import ListNotations.
Definition start_node raw ps:=packed 0[raw;ps].
Definition word_pending r ps:=packed 0[r;ps].
Definition body_pending ps l r d w:=packed 1[ps;l;r;d;w].
Definition pending_node k:=match k with Word r c=>word_pending r c|Body c l r d w=>body_pending c l r d(encode w)end.
Definition parsing k s:=packed 1[k;s].
Definition left_node ps l r d w p a x:=packed 2[ps;l;r;d;w;p;a;x].
Definition right_node ps r d w p a x b y:=packed 3[ps;r;d;w;p;a;x;b;y].
Definition fields_node w p l s:=packed 4[w;p;l;s].
Definition done_node ps out:=packed 5[ps;out].
Definition picture s:=match s with Start t c=>start_node t c|Parsing k p=>parsing(pending_node k)(PRAMSourceProgramRules.picture p)
 |L c l r d w p a x=>left_node c l r d(encode w)(encode p)(encode a)(encode x)
 |R c r d w p a x b y=>right_node c r d(encode w)(encode p)(encode a)(encode x)(encode b)(encode y)
 |Fields w p l s=>fields_node(encode w)(encode p)(encode l)(RAMSourceBankRules.picture s)|Done c p=>done_node c(encode p)end.
Fixpoint pack_code xs:=match xs with []=>encode(Op Drop)|x::xs=>fan_node x(pack_code xs)end.
Definition load_node a b x y:=pack_code[Cell a(encode(Op Left));Cell b(encode(Op Left));Cell x(encode(Op Right));Cell y(encode(Op Right))].
Definition shell_node w p l s:=let test:=Cell(PRAMSourceProgramRules.zip(encode(project 4))w)(encode(Op(MapOp(Arithmetic PRAMProgram.Smaller)))) in
 Cell(fan_node(encode(Op Identity))(Cell l(Cell(encode initialize_code)(Cell(choose_code_node test p(encode outside))(encode(Op Write))))))s.
Lemma load_image a b x y:load_node(encode a)(encode b)(encode x)(encode y)=encode(payload a b x y). Proof. reflexivity. Qed.
Lemma shell_image w p l s:shell_node(encode w)(encode p)(encode l)(encode s)=encode(shell w p l s). Proof. reflexivity. Qed.
Inductive site:=start_word|start_body|start_left|read_left|start_right|read_right|start_fields|end_fields.
Definition row s:patch:=let a:=Wire 0 in let b:=Wire 1 in let c:=Wire 2 in let d:=Wire 3 in let e:=Wire 4 in
 let f:=Wire 5 in let g:=Wire 6 in let h:=Wire 7 in let i:=Wire 8 in let lift:=Cell(encode(Op Right)) in
 match s with
 |start_word=>(start_node(Cell a b)c,parsing(word_pending b c)(PRAMSourceProgramRules.literal a Nil Nil))
 |start_body=>(parsing(word_pending(chain[a;b;c;d])e)(PRAMSourceProgramRules.returned f Nil),parsing(body_pending e a b c f)(PRAMSourceProgramRules.parsing Program d Nil))
 |start_left=>(parsing(body_pending a b c d e)(PRAMSourceProgramRules.returned f Nil),left_node a b c d e f(encode(Op Left))(encode(Op Left)))
 |read_left=>(left_node a(NetWords.Bit false b)c d e f g h,left_node a b c d e f(lift g)(lift h))
 |start_right=>(left_node a Nil c d e f g h,right_node a c d e f g h(encode(Op Left))(encode(Op Left)))
 |read_right=>(right_node a(NetWords.Bit false b)c d e f g h i,right_node a b c d e f g(lift h)(lift i))
 |start_fields=>(right_node a Nil b c d e f g h,fields_node c d(load_node e g f h)(RAMSourceBankRules.loop_node a(RAMSourceBankRules.before b)Nil Nil))
 |end_fields=>(fields_node a b c(RAMSourceBankRules.done_node d e),done_node d(shell_node a b c e))end.
Definition heads:=map row[start_word;start_body;start_left;read_left;start_right;read_right;start_fields;end_fields].
Definition stock:=heads++map(wrap 1 1)PRAMSourceProgramPath.stock++map(wrap 4 3)RAMSourceBankRules.all_sites.
Lemma member s:In(row s)stock.
Proof. unfold stock;apply in_or_app;left;apply in_map;destruct s;cbn;tauto. Qed.
Lemma row_linear s:linear(row s).
Proof.
 destruct s;unfold linear;cbn [row fst snd];unfold start_node,parsing,word_pending,body_pending,left_node,right_node,fields_node,done_node,load_node,shell_node,
 RAMSourceBankRules.loop_node,RAMSourceBankRules.before,RAMSourceBankRules.done_node,PRAMSourceProgramRules.parsing,PRAMSourceProgramRules.literal,PRAMSourceProgramRules.returned,
 choose_code_node,PRAMSourceProgramRules.zip;cbn [pack_code chain];unfold fan_node;wire_simpl.
 all:split;[apply NoDup_Permutation|]. all:try solve[repeat constructor;cbn;intuition congruence];cbn;intuition congruence.
Qed.
Lemma static_rules:Forall linear stock.
Proof. unfold stock;apply Forall_app;split.
 - apply Forall_forall;intros p I;apply in_map_iff in I as [r[<- _]];apply row_linear.
 - apply Forall_app;split;apply Forall_forall;intros p I;apply in_map_iff in I as [r[<- In]];apply wrapped_linear.
   + exact ((proj1(Forall_forall _ _) installed) r In).
   + apply in_map_iff in In as [id[<- _]];apply RAMSourceBankRules.linear_row.
Qed.
Lemma separate:orthogonal stock=true.
Proof. vm_compute;reflexivity. Qed.
Definition trace x n y:=path stock(picture x)n(picture y).
Lemma parsed k s n t:PRAMSourceProgramPath.trace s n t->trace(Parsing k s)n(Parsing k t).
Proof. intro P;pose proof(wrapped_path _ _ _ _ P 1 [pending_node k])as T.
 eapply lift_path;[exact T|unfold stock;intros x I;apply in_or_app;right;apply in_or_app;now left]. Qed.
Lemma stored w p l s n t:path RAMSourceBankRules.all_sites(RAMSourceBankRules.picture s)n(RAMSourceBankRules.picture t)->
 trace(Fields w p l s)n(Fields w p l t).
Proof. intro P;pose proof(wrapped_path _ _ _ _ P 4 [encode w;encode p;encode l])as T.
 eapply lift_path;[exact T|unfold stock;intros x I;apply in_or_app;right;apply in_or_app;now right]. Qed.
Lemma through x n y:trace x n y->forall m z,trace y m z->trace x(n+m)z.
Proof. intros P m z Q;exact(joined _ _ _ _ P _ _ Q). Qed.
Lemma step_host site s t n env:plug env(fst(row site))=picture s->plug env(snd(row site))=picture(NetSourceCommand.step s)->
 trace(NetSourceCommand.step s)n t->trace s(S n)t.
Proof. intros A B T;eapply fire;[apply member|exists env;split;[exact A|exact B]|exact T]. Qed.
Ltac step_row key values:=eapply step_host with(site:=key)(env:=values);[reflexivity|reflexivity|].
Lemma left_ports n:forall k ps r d w p,trace(L ps(port_node n)r d w p(project k)(project k))n
 (L ps Nil r d w p(project(n+k))(project(n+k))).
Proof. induction n;intros;[apply stay|step_row read_left [ps;port_node n;r;d;encode w;encode p;encode(project k);encode(project k)];
 replace(S n+k)with(n+S k)by lia;apply(IHn(S k))]. Qed.
Lemma right_ports n:forall k ps d w p a x,trace(R ps(port_node n)d w p a x(project k)(project k))n
 (R ps Nil d w p a x(project(n+k))(project(n+k))).
Proof. induction n;intros;[apply stay|step_row read_right [ps;port_node n;d;encode w;encode p;encode a;encode x;encode(project k);encode(project k)];
 replace(S n+k)with(n+S k)by lia;apply(IHn(S k))]. Qed.
Theorem emit_command ports c (w:nat):destination c<ports->exists n,trace(Start(command_node c)(port_node ports))n(Done(port_node ports)(command_code ports w c)) /\ n<=fee ports c.
Proof. intros Dest;set(ps:=port_node ports);set(l:=left_port c);set(r:=right_port c);set(d:=port_node(destination c));set(p:=lane_program c);
 set(rest:=chain[port_node l;port_node r;d;program_node p]);set(wcode:=literal_site(Op(BroadcastWord(numeral(width c)))));set(pc:=compile_program 0 p).
 pose proof(parsed(Word rest ps)_ _ _ (PRAMSourceProgramPath.literal_steps(numeral(width c))End))as X;fold wcode in X.
 pose proof(parsed(Body ps(port_node l)(port_node r)d wcode)_ _ _ (PRAMSourceProgramPath.program_exact p End))as Y;fold pc in Y.
 pose proof(left_ports l 0 ps(port_node r)d wcode pc)as J;rewrite Nat.add_0_r in J;
 pose proof(right_ports r 0 ps d wcode pc(project l)(project l))as K;rewrite Nat.add_0_r in K;
 destruct(RAMSourceBankRules.store_program ports(destination c) Dest)as [u [Bank U]];set(load:=payload(project l)(project r)(project l)(project r));
 pose proof(stored wcode pc load _ _ _ Bank)as V;fold ps d in V.
 exists(S((2*length(numeral(width c))+2)+S(pfee p+S(l+S(r+S(u+1))))));split;[|unfold fee;fold p l r;lia].
 step_row start_word [nat_word(width c);rest;ps];eapply through;[exact X|].
 step_row start_body [port_node l;port_node r;d;program_node p;ps;encode wcode];eapply through;[exact Y|].
 step_row start_left [ps;port_node l;port_node r;d;encode wcode;encode pc];eapply through;[exact J|].
 step_row start_right [ps;Nil;port_node r;d;encode wcode;encode pc;encode(project l);encode(project l)];eapply through;[exact K|].
 step_row start_fields [ps;d;encode wcode;encode pc;encode(project l);encode(project l);encode(project r);encode(project r)];
 eapply through;[exact V|].
 step_row end_fields [encode wcode;encode pc;encode load;ps;encode(store_code ports(destination c))];rewrite <-shell_exact;apply stay.
Qed.
