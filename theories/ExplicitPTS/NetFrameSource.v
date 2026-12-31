From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes FrameDriver PRAMProgram PRAMState PRAMScan NetWords NetBits NetCompileTemplate NetFrameTemplate PRAMSourceTape PRAMStencil PRAMCommandStencil RAMStencilQuote.
Import ListNotations.
Fixpoint literals_by fn e:=match e with Const n=>imm(fn n)|Lane|Var _=>expr e|Half a=>half(literals_by fn a)
 |ReadAt s a=>load s(literals_by fn a)|Calc op a b=>calc op(literals_by fn a)(literals_by fn b)
 |Select c a b=>choose(literals_by fn c)(literals_by fn a)(literals_by fn b) end.
Fixpoint program_by fn p:=match p with Publish a b=>publish(literals_by fn a)(literals_by fn b)
 |Assign r e t=>assign r(literals_by fn e)(program_by fn t)|Branch e t g=>branch(literals_by fn e)(program_by fn t)(program_by fn g)end.
Lemma literals_at fn f v e:build(literals_by fn e)f v=expr_node(rename_expr(fun x=>read f(fn x))e).
Proof. induction e;cbn [literals_by rename_expr expr_node];unfold imm,expr,load,calc,choose,half,PRAMStencil.tagged;cbn [build tuple fold_right];now rewrite ?IHe,?IHe1,?IHe2,?IHe3. Qed.
Lemma program_at fn f v p:build(program_by fn p)f v=program_node(rename_program(fun x=>read f(fn x))p).
Proof. induction p;cbn [program_by rename_program program_node];unfold publish,assign,branch,PRAMStencil.tagged;cbn [build tuple fold_right];now rewrite !literals_at,?IHp,?IHp1,?IHp2. Qed.
Definition fields n:=fun x=>if x=?61 then n else constant x.
Definition first n k:=let setcol i p:=cmd n (constant 0)(constant 0)(constant i) (body p) in
 tuple[setcol 1 decode;setcol 2(lane_program(decode_end 0));cmd n(constant 1)(constant 0)(constant 3)(body(lane_program(decode_arg 0)));
 cmd n(constant 1)(constant 2)(constant 4)(program_by(fields n)(program_for 61 k))].
Lemma first_at n k f v:build(first n k)f v=commands(columns(read f n)++[frame(read f n)k]).
Proof. set(F:=fun x=>read f(fields n x));assert(Same:forall x,x<=58->F x=x)by(intros x X;unfold F,fields;rewrite(proj2(Nat.eqb_neq x 61)ltac:(lia));reflexivity).
 unfold first;rewrite build_tuple;cbn [map];
 assert(P:build(program_by(fields n)(program_for 61 k))f v=program_node(program_for(read f n)k)).
 { rewrite program_at;fold F;rewrite(framing_renamed F 61 k Same);reflexivity. }
 rewrite(build_cmd _ _ _ _ _ _ _ _ P);reflexivity. Qed.
Definition quarters w:=halve(halve w).
Lemma quarters_at w f:read f(quarters w)=read f w/4.
Proof. unfold quarters;cbn [read];rewrite Nat.Div0.div_div;reflexivity. Qed.
Definition last words n:=let no:=body(Publish Lane(Const 0))in let stop:=
 publish lane(calc Same(load LeftBank(imm(minus n(constant 1))))(imm(constant 0)))in
 one(cmd(constant 1)(constant 4)(constant 4)(constant 5)
 (zero_case(minus words(times(constant 4)n))(zero_case n no stop)no)).
Lemma last_at w f v:build(last w(quarters w))f v=commands[finish(read f w)(read f w/4)].
Proof. set(y:=read f w);unfold last,one;cbn [build];unfold commands;cbn [map chain];f_equal;
 apply build_cmd;cbn [build read];rewrite quarters_at;fold y;
 pose proof(Nat.div_mod y 4 ltac:(lia))as D;replace(y-4*(y/4))with(y mod 4)by lia;unfold finish;destruct(y mod 4=?0), (y/4)as [|k]eqn:K;try reflexivity.
 change(program_node(Publish Lane(eqE(ReadAt LeftBank(Const(read f(quarters w)-1)))(Const 0)))=program_node(result_code(S k)));rewrite quarters_at;fold y;rewrite K;cbn [Nat.sub];now rewrite Nat.sub_0_r. Qed.
Definition source words k:=let n:=quarters words in join(first n k)(join(scan n(constant 4)(depth n))(last words n)).
Theorem source_exact words k f v:build(source words k)f v=commands(driver(read f words)k).
Proof. unfold source,driver;rewrite <-quarters_at;replace(columns(read f(quarters words))++frame(read f(quarters words)) k::PRAMState.scan_commands(read f(quarters words))4(scan_depth(read f(quarters words)))++[finish(read f words)(read f(quarters words))])with
 ((columns(read f(quarters words))++[frame(read f(quarters words))k])++PRAMState.scan_commands(read f(quarters words))4(scan_depth(read f(quarters words)))++[finish(read f words)(read f(quarters words))])by(now rewrite <-app_assoc);
 apply build_join;[apply first_at|apply build_join;[apply scan_at|rewrite quarters_at;apply last_at]]. Qed.
