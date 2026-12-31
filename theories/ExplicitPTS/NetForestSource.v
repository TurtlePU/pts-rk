From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMAncestors RAMForestLevels RAMForestParent RAMForestQuery RAMForestProgram RAMForestDirectory RAMForestDriver RAMForestScope BankLayout RAMFrameLanes FrameDriver PRAMProgram PRAMState PRAMScan NetWords NetBits PRAMSourceTape PRAMStencil PRAMCommandStencil RAMStencilQuote NetFrameSource.
Import ListNotations.
Inductive task:=Minimum|Back|Tower|Descent|ScopeTower|Jump42|Jump43|Jump59.
Definition step what n j:=match what with
 |Minimum=>minimum_cmd n 100 j|Back=>at_level n 100 j (temp n)(temp n)
 |Tower=>extend_cmd n 100 j|ScopeTower=>extend_cmd n(RAMForestScope.base n)j|Descent=>qcmd n 100 j(temp n)
 |Jump42=>jump_cmd n 42 42|Jump43=>jump_cmd n 43 43|Jump59=>jump_cmd(S n)59 59 end.
Definition rounds what n j:=match what with
 |Minimum=>RAMForestParent.table n 100 j|Back=>RAMForestParent.search n 100 j(temp n)
 |Tower=>RAMForestQuery.table n 100 j|ScopeTower=>RAMForestQuery.table n(RAMForestScope.base n)j|Descent=>descend n 100 j(temp n)
 |Jump42=>powers n 42 j|Jump43=>powers n 43 j|Jump59=>powers(S n)59 j end.
Definition forward what:=match what with Minimum|Tower|ScopeTower=>true|_=>false end.
Ltac emit_rows:=unfold represents;unshelve eexists;[shelve|];intros f v;
 lazymatch goal with |-build ?a f v=commands ?xs=>let rows:=eval cbv beta iota zeta delta [step glob temp tower RAMForestScope.base] in xs in
 let t:=quote_list f rows in unify a t;reflexivity end.
Definition one_step what n j:represents (fun f=>[step what(read f n)(read f j)]).
Proof. destruct what;emit_rows. Defined.
Definition many what n k:=let next:=template(one_step what(up n)(input 0))in
 loop k PRAMCommandStencil.empty(if forward what then join(slot 0)next else join next(slot 0)).
Lemma many_at what n k f v:build(many what n k)f v=commands(rounds what(read f n)(read f k)).
Proof. unfold many;apply(build_loop _ _ _ _ _ (fun j=>commands(rounds what(read f n)j)));[destruct what;reflexivity|].
 intro j;set(l:=rounds what(read f n)j);assert(E:forall w,build(template(one_step what(up n)(input 0)))(j::f) w=commands[step what(read f n)j])by(intro w;rewrite emitted,read_up;reflexivity).
 destruct what;cbn [forward rounds RAMForestParent.table RAMForestParent.search RAMForestQuery.table descend powers repeat] in *;
 try solve[apply build_join;[reflexivity|apply E]]. all:lazymatch goal with |- build _ _ _=commands(?c::?tail)=>apply(build_join _ _ _ _ [c] tail);[apply E|reflexivity] end. Qed.
Inductive piece:=Batch(which:task)|Scans(p:nat)|FixedRows(index:nat).
Definition part id n:=match id with
 |0=>[mirror_cmd n 2 100]|1=>[RAMForestParent.init n(temp n)]|2=>[parent_cmd n(temp n)40;combine n 1 2 56;link_cmd n binding 40 56 57;link_cmd n component 40 56 42]
 |3=>[rank_link n 40 1 43]|4=>[cast_link n 1 59]|5=>[column n 59 44 0 1;concatenate n n 40 0 57 0 100]
 |6=>[column n (100+scan_depth n)41 n 1;RAMForestQuery.init_cmd n(temp n)]|7=>[final_cmd n(temp n)45]
 |8=>[tally_cmd n]|9=>count_cmd n::map(instruction n)(seq 47 8)++sanitize n public
 |10=>[link_cmd n previous_entry 40 56 91;concatenate n n 40 0 91 0(RAMForestScope.base n)]
 |11=>[glob n(scan_depth n);concatenate n n 41 0 92 0 93;allow n;RAMForestScope.reject n]
 |_=>[]end.
Definition batch id n:represents (fun f=>part id(read f n)).
Proof. do 12 (destruct id as [|id];[unfold part;emit_rows|]);exists(fixed Nil);reflexivity. Defined.
Definition emitted_piece n p:=match p with FixedRows id=>template(batch id n)|Scans bank=>scan n(constant bank)(depth n)|Batch t=>many t n(depth n)end.
Definition primitive n p:=match p with FixedRows id=>part id n|Scans bank=>scan_commands n bank(scan_depth n)|Batch t=>rounds t n(scan_depth n)end.
Fixpoint sequence n ps:=match ps with []=>PRAMCommandStencil.empty|p::tl=>join(emitted_piece n p)(sequence n tl)end.
Lemma sequence_at n ps f v:build(sequence n ps)f v=commands(flat_map(primitive(read f n))ps).
Proof. induction ps as [|p tl IH];[reflexivity|];apply build_join;[destruct p;[apply many_at|apply scan_at|apply emitted]|apply IH]. Qed.
Definition package:=[FixedRows 0;Batch Minimum;FixedRows 1;Batch Back;FixedRows 2;Batch Jump42;FixedRows 3;Batch Jump43;FixedRows 4;Batch Jump59;
 FixedRows 5;Batch Tower;FixedRows 6;Batch Descent;FixedRows 7;FixedRows 8;Scans 55;FixedRows 9].
Lemma package_exact n:flat_map(primitive n)package=forest n++directory_program n++sanitize n public.
Proof. cbn [package flat_map primitive part forest seq RAMForestProgram.stages RAMForestParent.program rounds tower List.app directory_program];
 repeat first[rewrite <-app_assoc|rewrite app_nil_r|progress cbn [List.app]];reflexivity. Qed.
Definition pre words kind:=join(NetFrameSource.source words kind)(sequence(quarters words) package).
Lemma prep_at words kind f v:build(pre words kind)f v=commands(preprocess(read f words)kind).
Proof. unfold pre,preprocess;apply build_join;[apply source_exact|rewrite sequence_at,quarters_at,package_exact;reflexivity]. Qed.
Definition scope_prefix:=[FixedRows 10;Batch ScopeTower;FixedRows 11;Scans 95].
Definition scope_source n:=let no:=body(Publish Lane(Const 0)) in let stop:=publish lane(calc Same(load LeftBank(imm(minus n(constant 1))))(imm(constant 0)))in
 join(sequence n scope_prefix)(one(cmd(constant 1)(constant 95)(constant 95)(constant 58)(zero_case n no stop))).
Lemma scope_at n f v:build(scope_source n)f v=commands(RAMForestScope.scope(read f n)).
Proof. unfold scope_source;set(k:=read f n).
 assert(Parts:RAMForestScope.scope k=flat_map(primitive k)scope_prefix++[Command 1 95 95 58(result_code k)]).
 { cbn [RAMForestScope.scope scope_prefix flat_map primitive part rounds List.app];repeat first[rewrite <-app_assoc|rewrite app_nil_r|progress cbn [List.app]];reflexivity. }
 rewrite Parts;apply build_join;[apply sequence_at|];unfold one;cbn [build];unfold commands;cbn [map chain];f_equal;apply build_cmd;cbn [build];fold k;destruct k as [|j]eqn:E;[reflexivity|].
 change(program_node(Publish Lane(eqE(ReadAt LeftBank(Const(read f n-1)))(Const 0)))=program_node(result_code(S j)));fold k;rewrite E;cbn [Nat.sub];now rewrite Nat.sub_0_r. Qed.
