From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec RAMFrameLanes PRAMProgram PRAMScan PRAMState PRAMRows PRAMNames
 RAMEraseScan RAMErasePointers RAMEraseGather RAMEraseColumns RAMErasePacking RAMEraseProgram RAMEraseArena
 PRAMTables RangeMachine GroupMachine GroupedRanges RadixMachine BankLayout MachineRun MachinePorts
 NetBounds NetPrecision NetStore NetFrameWidth RAMStaticCode RAMScaledWidth.
Import ListNotations.

Lemma halving h e:linear_expr (quotient h e)=linear_expr e /\literals (quotient h e)=literals e /\
 expression_size (quotient h e)=h+expression_size e.
Proof. induction h as [|h [L [M S]]];cbn [quotient linear_expr literals expression_size];repeat split;auto;lia. Qed.
Lemma original_ok xs K:32<=K->capacity xs<=K->command_ok 31 K (original_cmd (rounds xs) 6 7).
Proof.
 intros O C;set (h:=rounds xs);change (2^h<=K) in C;unfold original_cmd,original_code,minusE;unfold command_ok,ports_ok,regular;
 split;[split;[intros [];cbn;lia|cbn;lia]|];split;[exact C|].
 destruct (halving h (ReadAt LeftBank Lane)) as [L [M S]];pose proof (quotient_budget h (ReadAt LeftBank Lane)) as B.
 cbn [lane_program];split;[cbn [linear_program linear_expr];rewrite L;simple_linear|].
 split;[cbn [constants literals];rewrite M;cbn [literals];lia|cbn [budget PRAMProgram.expression_bound expression_size program_size];rewrite S,B;cbn [expression_size PRAMProgram.expression_bound];lia].
Qed.
Lemma gather_ok xs K:32<=K->lanes_out xs<=K->capacity xs<=K->command_ok 31 K (gather_slot xs (lanes_out xs) 8 19).
Proof.
 intros O B Cap;unfold gather_slot,command_ok,ports_ok,regular,plusE;
 set (k:=S (rounds xs));clearbody k;destruct (regular_search K k ltac:(lia)) as [X [V Z]];
 repeat split;try solve [intros [];cbn;lia|cbn;lia].
 all: cbn [lane_program linear_program linear_expr constants literals program_size expression_size budget PRAMProgram.expression_bound];
   first [simple_linear;exact X|repeat apply Nat.max_lub;lia|lia].
Qed.
Lemma field_record xs K f a d:32<=K->2*length xs<=K->a<31->d<31-> command_ok 31 K (record_cmd xs f 0 a d).
Proof.
 intros;destruct f;unfold record_cmd;cbn [packet_expr];unfold encode_token,primary,tag_is,andE,negE,plusE,eqE,ltE;fixed_cmd.
Qed.
Lemma reordered xs K f a d:32<=K->length xs<=K->2*capacity xs<=K->a<31->d<31->command_ok 31 K (reorder xs f 7 a d).
Proof. intros;destruct f;unfold reorder,pad,plusE,ltE;fixed_cmd. Qed.
Lemma dense_ok xs K a d pad:32<=K->2*capacity xs<=K->lanes_out xs<=K->a<31->d<31->pad<=K->
 command_ok 31 K (select_cmd xs (lanes_out xs) 20 a d pad).
Proof. intros;unfold select_cmd,ltE;fixed_cmd. Qed.
Lemma stage_ok xs K k:32<=K->S(length xs)+lanes_out xs<=K->2^scan_depth (capacity xs)<=K->
 2*rounds xs<=K->5<=k<30->pass 31 K (recipe xs k).
Proof.
 intros O Width Scan H J;pose proof (PRAMScan.covers (length xs)) as Cover;change (length xs<=capacity xs) in Cover.
 assert (Cap:2*capacity xs<=K) by (unfold lanes_out in Width;lia).
 assert (Q:lanes_out xs<=K) by lia.
 assert (G:In k (seq 5 25)) by (apply in_seq;lia);cbn in G;
 repeat (destruct G as [G|G];[subst k;shelve|]);contradiction.
 Unshelve. all: cbn [recipe].
 - constructor;[unfold padding,ltE;fixed_cmd|constructor].
 - unfold construct;constructor;[unfold tag_bank,plusE;change (2^rounds xs) with (capacity xs);fixed_cmd|].
   apply sorts;change (2^rounds xs) with (capacity xs);lia.
 - constructor;[apply original_ok;lia|constructor].
 - constructor;[unfold width_cmd,width_code,ltE,eqE;cbn [opcode];fixed_cmd|apply all_scans;lia].
 - constructor;[unfold boundary_command,plusE;fixed_cmd|constructor].
 - constructor;[unfold boundary_command,plusE;fixed_cmd|constructor].
 - constructor;[apply bounds_ok;lia|constructor].
 - constructor;[apply bounds_ok;lia|constructor].
 - constructor;[unfold safe_cmd,term_bit,andE,negE,eqE,ltE;fixed_cmd|constructor].
 - constructor;[unfold safe_cmd,term_bit,andE,negE,eqE,ltE;fixed_cmd|constructor].
 - constructor;[unfold acc_cmd,beforeE,eqE,minusE;fixed_cmd|constructor].
 - constructor;[unfold acc_cmd,beforeE,eqE,minusE;fixed_cmd|constructor].
 - constructor;[unfold diff_cmd,minusE;fixed_cmd|constructor].
 - constructor;[unfold extent_cmd,term_bit,andE,negE,eqE,ltE;fixed_cmd|constructor].
 - constructor;[apply gather_ok;lia|constructor].
 - constructor;[unfold addr_cmd,beforeE,plusE,minusE,ltE,eqE;fixed_cmd|constructor].
 - constructor;[apply field_record;lia|constructor].
 - constructor;[apply field_record;lia|constructor].
 - constructor;[apply field_record;lia|constructor].
 - constructor;[apply reordered;lia|constructor].
 - constructor;[apply reordered;lia|constructor].
 - constructor;[apply reordered;lia|constructor].
 - constructor;[apply dense_ok;lia|constructor].
 - constructor;[apply dense_ok;lia|constructor].
 - constructor;[apply dense_ok;lia|constructor].
Qed.
Lemma core_pass xs K:32<=K->stride xs<=K->2^scan_depth (capacity xs)<=K->2*rounds xs<=K->pass 31 K (build xs).
Proof.
 intros O Q S H;apply Forall_forall;intros c X;apply in_flat_map in X as [k [I L]];apply in_seq in I.
 exact (proj1 (Forall_forall _ _) (stage_ok xs K k O Q S H ltac:(lia)) c L).
Qed.
Lemma assembled xs K:32<=K->stride xs<=K->2^scan_depth (capacity xs)<=K->2*rounds xs<=K->
 pass 100 K (RAMEraseArena.program xs).
Proof.
 intros O Q Scan H;unfold RAMEraseArena.program;apply pass_app.
 - unfold erasure;apply rename_pass with (P:=31);[intros [|[|[|[|[|p]]]]] B;cbn [RAMEraseArena.port];lia|apply core_pass;assumption].
 - assert (L:S(length xs)+lanes_out xs<=K) by exact Q.
   assert (Cap:capacity xs<=K) by (unfold lanes_out in L;lia).
   unfold columns;apply pass_app.
   + unfold fields;cbn [map];constructor;[unfold raw_cmd,word_raw,plusE,eqE;fixed_cmd|].
     constructor;[unfold raw_cmd;fixed_cmd|constructor;[unfold raw_cmd,ltE,minusE;fixed_cmd|constructor]].
   + apply pass_app;[unfold fields;cbn [map];repeat (apply Forall_cons;[apply join_ok;cbn [field_port RAMEraseArena.port];lia|]);constructor|].
     unfold finish;constructor;[fixed_cmd|constructor;[fixed_cmd|constructor]].
Qed.
