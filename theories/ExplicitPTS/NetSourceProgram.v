From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit NetEnv NetVector NetProgram PRAMSourceTape PRAMProgram NetSearchTemplate.
Import ListNotations.

(** The decoder examines a bounded prefix for constructor, register, and
    operator tags. Immediate words are read and restored one bit per step. *)
Fixpoint tag fuel t:=match fuel,t with S k,NetWords.Bit false r=>S(tag k r)|_,_=>0 end.
Definition envreg a:=match tag 4 a with 0=>LowReg|1=>HighReg|2=>MidReg|3=>KeyReg|_=>PivotReg end.
Definition arith a:=match tag 5 a with 0=>Plus|1=>Minus|2=>Times|3=>Smaller|4=>Same|_=>PRAMProgram.Bit end.
Definition bank a:=match tag 1 a with 0=>LeftBank|_=>RightBank end.
Inductive category:=Expression|Program.
Inductive unary_op:=DoHalf|DoRead(s:source).
Inductive two_op:=Operator(o:arithmetic)|PublishPair|Binding(r:reg).
Definition single op a:=match op with DoHalf=>Seq a(Op(MapOp Halve))|DoRead s=>
 Seq(fan(project(memory_slot s))(fan a(project(2+memory_slot s))))(Seq(Op Fetch)(Op(MapOp Normalize)))end.
Definition paired op a b:=match op with Operator o=>Seq(zip_code a b)(Op(MapOp(Arithmetic o)))|PublishPair=>zip_code a b|Binding r=>assignment r a b end.
Inductive context:=End|Unary(o:unary_op)(k:context)|Next(o:two_op)(t:category)(b:tree)(k:context)|Finish(o:two_op)(a:code)(k:context)
 |First(t:category)(a b:tree)(k:context)|Second(t:category)(c:code)(b:tree)(k:context)|Third(c a:code)(k:context).
Inductive state:=Parse(t:category)(x:tree)(k:context)|Literal(x:tree)(acc:list bool)(k:context)|Rewind(back out:list bool)(k:context)|Done(p:code)(k:context).
Definition step s:=match s with
 |Parse Expression (Cell num fields) k=>match tag 6 num,fields with
 |0,Cell x Nil=>Literal x [] k|1,Nil=>Done(project 4)k|2,Cell r Nil=>Done(project(register_slot(envreg r)))k
 |3,Cell a Nil=>Parse Expression a(Unary DoHalf k)|4,Cell b(Cell a Nil)=>Parse Expression a(Unary(DoRead(bank b))k)
 |5,Cell o(Cell a(Cell b Nil))=>Parse Expression a(Next(Operator(arith o))Expression b k)
 |6,Cell c(Cell a(Cell b Nil))=>Parse Expression c(First Expression a b k)|_,_=>s end
 |Parse Program (Cell num fields) k=>match tag 2 num,fields with
 |0,Cell a(Cell b Nil)=>Parse Expression a(Next PublishPair Expression b k)
 |1,Cell r(Cell a(Cell b Nil))=>Parse Expression a(Next(Binding(envreg r))Program b k)
 |2,Cell c(Cell a(Cell b Nil))=>Parse Expression c(First Program a b k)|_,_=>s end
 |Literal(NetWords.Bit b tl) out k=>Literal tl(b::out)k|Literal Nil out k=>Rewind out [] k
 |Rewind(b::tl) out k=>Rewind tl(b::out)k|Rewind [] out k=>Done(literal_site(Op(BroadcastWord out)))k
 |Done a(Unary o k)=>Done(single o a)k|Done a(Next o t b k)=>Parse t b(Finish o a k)|Done b(Finish o a k)=>Done(paired o a b)k
 |Done c(First t a b k)=>Parse t a(Second t c b k)|Done a(Second t c b k)=>Parse t b(Third c a k)|Done b(Third c a k)=>Done(choose_code c a b)k
 |_=>s end.
Inductive steps:state->nat->state->Prop:=idle s:steps s 0 s|next s t n:steps(step s)n t->steps s(S n)t.
Lemma through a n b:steps a n b->forall m c,steps b m c->steps a(n+m)c.
Proof. induction 1;intros;cbn;auto using next. Qed.
Lemma restore back:forall out k,steps(Rewind back out k)(S(length back))(Done(literal_site(Op(BroadcastWord(rev back++out))))k).
Proof. induction back;intros;[apply next,idle|apply next;replace(rev(a::back)++out)with(rev back++a::out) by (cbn [rev];now rewrite <-app_assoc);apply IHback]. Qed.
Lemma reading xs:forall out k,steps(Literal(stream xs)out k)(S(length xs))(Rewind(rev xs++out)[]k).
Proof. induction xs;intros;[apply next,idle|apply next;replace(rev(a::xs)++out)with(rev xs++a::out)by(cbn [rev];now rewrite <-app_assoc);apply IHxs]. Qed.
Lemma literal_steps xs k:steps(Literal(stream xs)[]k)(2*length xs+2)(Done(literal_site(Op(BroadcastWord xs)))k).
Proof. pose proof(reading xs [] k)as X;rewrite app_nil_r in X;pose proof(restore(rev xs)[]k)as Y;rewrite rev_involutive,app_nil_r,rev_length in Y;
 replace(2*length xs+2)with(S(length xs)+S(length xs))by lia;eapply through;eassumption. Qed.
Fixpoint efee e:=match e with Const n=>3+2*length(numeral n)|Lane|Var _=>1|Half a|ReadAt _ a=>2+efee a
 |Calc _ a b=>3+efee a+efee b|Select c a b=>4+efee c+efee a+efee b end.
Fixpoint pfee p:=match p with Publish a b=>3+efee a+efee b|Assign _ e t=>3+efee e+pfee t|Branch e a b=>4+efee e+pfee a+pfee b end.
Lemma step_one s:steps s 1(step s). Proof. apply next,idle. Qed.
Theorem expression_exact e:forall k,steps(Parse Expression(expr_node e)k)(efee e)(Done(NetVector.compile 0 e)k).
Proof. induction e as [n| |r|e IH|s e IH|op a A b B|c C a A b B];intros k;cbn [efee NetVector.compile].
 - apply next;replace(S(S(2*length(numeral n))))with(2*length(numeral n)+2)by lia;apply literal_steps.
 - apply next,idle.
 - destruct r;apply next,idle.
 - apply next;replace(S(efee e))with(efee e+1)by lia;eapply through;[apply IH|apply next,idle].
 - destruct s. all:apply next;replace(S(efee e))with(efee e+1)by lia;eapply through;[apply IH|apply next,idle].
 - destruct op. all:replace(3+efee a+efee b)with(S(efee a+S(efee b+1)))by lia;apply next;eapply through;[apply A|apply next;eapply through;[apply B|apply next,idle]].
 - replace(4+efee c+efee a+efee b)with(S(efee c+S(efee a+S(efee b+1))))by lia;apply next;eapply through;[apply C|apply next;eapply through;[apply A|apply next;eapply through;[apply B|apply next,idle]]]. Qed.
Theorem program_exact p:forall k,steps(Parse Program(program_node p)k)(pfee p)(Done(compile_program 0 p)k).
Proof. induction p as [a b|r e p IH|e a A b B];intros k;cbn [pfee compile_program].
 - replace(3+efee a+efee b)with(S(efee a+S(efee b+1)))by lia;apply next;eapply through;[apply expression_exact|apply next;eapply through;[apply expression_exact|apply next,idle]].
 - destruct r. all:replace(3+efee e+pfee p)with(S(efee e+S(pfee p+1)))by lia;apply next;eapply through;[apply expression_exact|apply next;eapply through;[apply IH|apply next,idle]].
 - replace(4+efee e+pfee a+pfee b)with(S(efee e+S(pfee a+S(pfee b+1))))by lia;apply next;eapply through;[apply expression_exact|apply next;eapply through;[apply A|apply next;eapply through;[apply B|apply next,idle]]]. Qed.
Lemma stream_agents xs:agents(stream xs)=S(length xs).
Proof. induction xs;cbn [stream length agents];lia. Qed.
Lemma expr_cost e:efee e<=3*agents(expr_node e).
Proof. induction e;cbn [efee expr_node PRAMSourceTape.tagged chain agents nat_word port_node];try unfold nat_word;rewrite ?stream_agents;lia. Qed.
Lemma program_cost p:pfee p<=3*agents(program_node p).
Proof. induction p as [a b|r e p IH|e a A b B];cbn [pfee program_node PRAMSourceTape.tagged chain agents port_node];
 try pose proof(expr_cost e);try pose proof(expr_cost a);try pose proof(expr_cost b);lia. Qed.
