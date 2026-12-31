From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun MachinePorts BankLayout FrameDriver RadixMachine RangeMachine GroupMachine RankBlocks RankQueries RankPorts RankAssembly RankCost RankPipeline RankDriver HeadColumns HeadProgram
 NetFrontShape NetForestShape NetFrontRates NetBounds NetPrecision NetStore NetScheduleBound NetFiniteRun NetKernelBudget NetWidthAnalysis NetFleetWidth RAMScaledWidth.
Import ListNotations.
Lemma rebase_scan n p k:map(rename RankDriver.base)(scan_commands n p k)=scan_commands n(RankDriver.base p)k.
Proof. induction k;cbn [scan_commands map];[reflexivity|now rewrite map_app,IHk]. Qed.
Lemma sorted_rows h r:r<=h+h->Forall(front_row h)(map(rename RankDriver.base)(sorting(2^h)4 5 r)).
Proof. induction r;intros R;cbn [sorting map];[constructor|rewrite map_app;apply Forall_app;split;[apply IHr;lia|]].
 caps h;pose proof(unary_exp h);unfold partition_pass;cbn [map];constructor;[syntax_row|];rewrite map_app,rebase_scan;apply Forall_app;split.
 - apply scan_rows;[lia|unfold RankDriver.base;lia|unfold scan_depth;rewrite Nat.log2_pow2 by lia;lia].
 - constructor;[syntax_row|constructor]. Qed.
Lemma level_rows h k:k<=h->Forall(front_row h)(map(rename RankDriver.base)(levels (2^h) 8 k)).
Proof. induction k;intros K;cbn [levels map];[constructor|rewrite map_app;apply Forall_app;split;[apply IHk;lia|constructor;[|constructor]]].
 caps h;assert(2^k<=2^h)by(apply Nat.pow_le_mono_r;lia);syntax_row. Qed.
Lemma queries_rows h k:k<=S h->Forall(front_row h)(map(rename RankDriver.base)(queries (2^h) 8 (10+h) k)).
Proof. induction k;intros K;cbn [queries map];[constructor|constructor;[|apply IHk;lia]].
 caps h;assert(2^k<=2^h)by(apply Nat.pow_le_mono_r;lia);syntax_row. Qed.
Lemma bounds_row h k:k<=S h->front_row h(rename RankDriver.base(bounds(2*2^h)(2^h)k 6 4 7)).
Proof. intro K;caps h;destruct(search_light k)as [Ad Lit];pose proof(additive_linear _ Ad)as Lin;pose proof(search_source k)as Size;
 unfold front_row,row_shape;cbn [bounds lane_program width left_port right_port destination rename RankDriver.base program_size expression_size constants literals linear_program linear_expr];repeat first[split|apply Nat.max_lub];auto;try lia;unfold RankDriver.base;lia. Qed.
Lemma shift_facts k e:linear_expr (RankPorts.shift k e)=linear_expr e /\literals(RankPorts.shift k e)=literals e /\expression_size(RankPorts.shift k e)=k+expression_size e.
Proof. induction k as [|k [Lin [Lit Size]]];cbn [RankPorts.shift linear_expr literals expression_size Nat.add];auto. Qed.
Lemma origin_row h:front_row h(rename RankDriver.base(by_origin h 3 4 8)).
Proof. caps h;destruct(shift_facts h (Var LowReg))as [Lin [Lit Size]];
 unfold front_row,row_shape;cbv beta iota zeta delta -[Nat.add Nat.mul Nat.sub Nat.div Nat.pow Nat.max Nat.min Nat.pred Nat.log2 Nat.log2_up scan_depth forest_lanes forest_ports forest_words forest_nodes RankPorts.shift];
 fold linear_expr literals expression_size;rewrite ?Lin,?Lit,?Size;cbn [linear_expr expression_size literals];repeat first [apply conj|apply Nat.max_lub];try exact I;try solve[left;exact I|right;exact I];try lia. change(linear_expr(RankPorts.shift h(Var LowReg)));rewrite Lin;exact I. Qed.
Lemma ranked_schedule h:Forall(front_row h)(map(rename RankDriver.base)(RankPipeline.schedule h)).
Proof. caps h;unfold RankPipeline.schedule;rewrite !map_app;apply Forall_app;split.
 - unfold construct;cbn [map];constructor;[syntax_row|apply sorted_rows;lia].
 - apply Forall_app;split;[cbn [map];constructor;[syntax_row|];constructor;[apply bounds_row;lia|];constructor;[apply origin_row|];constructor;[syntax_row|constructor]|].
   apply Forall_app;split;[apply level_rows;lia|];apply Forall_app;split;[apply queries_rows;lia|constructor;[syntax_row|constructor]]. Qed.
Fixpoint head_literal t:=match t with Immediate k=>k|Here|Count=>0|Get _ a|Succ a=>head_literal a
 |Sub a b=>Nat.max(head_literal a)(head_literal b)|IfLess a b c d|IfEq a b c d=>Nat.max(head_literal a)(Nat.max(head_literal b)(Nat.max(head_literal c)(head_literal d)))end.
Lemma head_literals n t U:5*n<=U->1<=U->head_literal t<=U->literals(HeadProgram.compile n t)<=U.
Proof. intros N One;induction t;cbn [HeadProgram.compile head_literal literals ltE eqE minusE plusE];intros T;try lia;
 destruct c;cbn [HeadProgram.index literals];specialize(IHt T);lia. Qed.
Lemma head_static n t:expression_size(HeadProgram.compile n t)=expression_size(HeadProgram.compile 0 t) /\ linear_expr(HeadProgram.compile n t).
Proof. induction t;try destruct c;cbn [HeadProgram.compile expression_size linear_expr ltE eqE plusE minusE];intuition congruence. Qed.
Lemma head_row h n:n<=2^h->front_row h(HeadProgram.command n 100 46 101).
Proof. intros N;caps h;destruct(head_static n head)as [Size Lin];assert(Imm:head_literal head<=58)by(vm_compute;lia);pose proof(head_literals n head (forest_words h) ltac:(lia) ltac:(lia) ltac:(lia)) as Values.
 assert(S:expression_size(HeadProgram.compile 0 head)<=7*1000) by (vm_compute;lia).
 unfold front_row,row_shape,HeadProgram.command;cbn [left_port right_port destination width lane_program program_size expression_size linear_program linear_expr constants literals];intuition lia. Qed.
Lemma rank_rows h n:n<=2^h->Forall(front_row h)(RankDriver.program n h).
Proof. intro N;caps h;unfold RankDriver.program,RankDriver.columns,preparation,HeadColumns.sources,blocks;
 rewrite !Forall_app;split;[|apply ranked_schedule];repeat split;
 cbn [HeadColumns.gather length List.app];repeat apply Forall_cons;try apply Forall_nil;first[apply head_row;assumption|syntax_row]. Qed.
