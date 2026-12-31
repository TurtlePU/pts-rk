From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes PRAMProgram PRAMState PRAMScan BankLayout MachinePorts GroupMachine RadixMachine RangeMachine HeadProgram HeadColumns RankSegments RankBlocks RankQueries RankPorts RankAssembly RankPipeline RankDriver
 NetWords NetBits PRAMSourceTape PRAMStencil PRAMCommandStencil RAMStencilQuote RAMStencilSort.
Import ListNotations.
Definition reg i:=constant(RankDriver.base i).
Ltac emit:=unfold represents;unshelve eexists;[shelve|];intros f v;
 lazymatch goal with |-build ?a f v=commands ?xs=>let rows:=eval cbv beta iota zeta delta [RankDriver.columns preparation gather sources blocks List.app length RankDriver.base] in xs in
 let t:=quote_list f rows in unify a t;reflexivity end.
Definition initial n h:represents (fun f=>RankDriver.columns(read f n)(2^read f h)). Proof. emit. Defined.
Definition part id h j:=let n:=2^h in let cursor:=10+h in map(rename RankDriver.base)(match id with
 |0=>[tag_bank n 0 4]|1=>[endpoints n 0 1 6]|2=>[RankPorts.init n 2 7 cursor]|3=>[level_command n 8 j]|4=>[query_cmd n 8 cursor j]|_=>[answer_cmd n cursor 7]end).
Definition single id h j:represents(fun f=>part id(read f h)(read f j)).
Proof. do 5(destruct id as [|id];[unfold part;cbn [map];emit|]);unfold part;cbn [map];emit. Defined.
Definition steps (t:bool) h count:=let row:=template(single (if t then 3 else 4)(up h)(input 0))in
 loop count PRAMCommandStencil.empty(if t then join(slot 0)row else join row(slot 0)).
Definition series (t:bool) h j:=map(rename RankDriver.base)(if t then levels (2^h) 8 j else queries(2^h)8(10+h)j).
Lemma steps_at t h k f v:build(steps t h k)f v=commands(series t(read f h)(read f k)).
Proof. unfold steps;apply(build_loop _ _ _ _ _ (fun j=>commands(series t(read f h)j)));[destruct t;reflexivity|].
 intro j;set(l:=series t(read f h)j);assert(E:forall w,build(template(single(if t then 3 else 4)(up h)(input 0)))(j::f) w=commands(part(if t then 3 else 4)(read f h)j))by(intro;rewrite emitted,read_up;reflexivity).
 destruct t;unfold series;cbn [levels queries];[rewrite map_app;apply build_join;[reflexivity|apply E]|cbn [map];apply(build_join _ _ _ _ [rename RankDriver.base(query_cmd(2^read f h)8(10+read f h)j)]);[apply E|reflexivity]]. Qed.
Definition shifts h:=loop h(expr(Var LowReg))(half(slot 0)).
Lemma shift_at h f v:build(shifts h)f v=expr_node(RankPorts.shift(read f h)(Var LowReg)).
Proof. apply(build_loop _ _ _ _ _ (fun j=>expr_node(RankPorts.shift j(Var LowReg))));reflexivity. Qed.
Definition origin h:=let n:=power h in one(cmd(times(constant 4)n)(reg 3)(reg 4)(reg 8)
 (assign LowReg(expr(ReadAt RightBank quotient))(assign HighReg(calc Minus(expr(Var LowReg))(calc Times(shifts h)(imm n)))
 (body(Publish Lane(ReadAt LeftBank(plusE(quadruple(Var HighReg))remainder))))))).
Lemma origin_at h f v:build(origin h)f v=commands[rename RankDriver.base(by_origin(read f h)3 4 8)].
Proof. unfold origin,one;cbn [build];unfold commands;cbn [map chain];f_equal;apply build_cmd;cbn [assign calc PRAMStencil.tagged tuple build fold_right];rewrite shift_at;reflexivity. Qed.
Definition source n h:=let k:=power h in let one0 i:=template(single i h(constant 0))in
 join(template(initial n h))(join(one0 0)(join(RAMStencilSort.sort k(reg 4)(reg 5)(plus h h))
 (join(one0 1)(join(one(PRAMCommandStencil.bounds(times(constant 2)k)k(succ h)(reg 6)(reg 4)(reg 7)))
 (join(origin h)(join(one0 2)(join(steps true h h)(join(steps false h(succ h))(one0 5))))))))).
Theorem source_at n h f v:build(source n h)f v=commands(RankDriver.program(read f n)(read f h)).
Proof. unfold source,RankDriver.program;apply build_join;[apply emitted|];unfold RankPipeline.schedule;rewrite !map_app;unfold construct;cbn [map];rewrite renamed_sort;
 set(k:=read f h);set(a:=RankDriver.base);cbn [List.app];let rec walk:=lazymatch goal with
 | |- build(join _ _) _ _=commands(?x::?xs)=>apply(build_join _ _ _ _ [x] xs);[first[apply emitted|apply origin_at|unfold one;cbn [build];unfold commands;cbn [map chain];f_equal;apply bounds_at]|walk]
 | |- build(join _ _) _ _=commands(?x++?xs)=>apply build_join;[first[apply sort_at|apply steps_at]|walk]
 | |- ?G=>first[apply emitted|idtac "MISSING" G;fail 100] end in walk. Qed.
