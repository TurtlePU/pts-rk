From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState PRAMRows PRAMNames PRAMTables PRAMClosed PRAMNamePorts PRAMScopePorts
 RAMEraseTables BankLayout NetBounds NetPrecision NetStore NetFrameWidth RAMStaticCode RAMScaledWidth.
Import ListNotations.

Lemma probe_ok n K:1<=K->n<=K->command_ok 8 K (probe_cmd n).
Proof.
 intros O N;unfold probe_cmd,search_program,command_ok,ports_ok,regular;
 set (k:=scan_depth n);clearbody k;destruct (regular_probe K k O) as [X [V Z]].
 repeat split;try solve [intros [];cbn;lia|cbn;lia].
 all: cbn [lane_program linear_program linear_expr constants literals program_size expression_size budget PRAMProgram.expression_bound];
   first [simple_linear;exact X|repeat apply Nat.max_lub;lia|lia].
Qed.
Lemma compress_ok n w K:1<=K->n<=K->w<=K->2^scan_depth n<=K->pass 8 K (compress n w).
Proof.
 intros;unfold compress;constructor;[apply copies;lia|];apply pass_app;[apply sorts;lia|].
 constructor;[apply copies;lia|constructor;[apply probe_ok;lia|constructor]].
Qed.
Lemma extend_ok n w k K:1<=K->n<=K->w<=K->2^scan_depth n<=K->(S k)*n<=K->pass 8 K (PRAMNamePorts.extend n w k).
Proof.
 intros;unfold PRAMNamePorts.extend;apply pass_app;[apply compress_ok;lia|constructor;[apply join_ok;lia|constructor]].
Qed.
Lemma names_ok n w h K:1<=K->S n<=K->w<=K->pair_bits n<=K->
 2^scan_depth n<=K->2^h<=K->(S h)*n<=K->pass 8 K (levels n w h).
Proof.
 intros O N W Pair Cap;induction h as [|h IH];intros Pow Rows;cbn [levels];[apply extend_ok;lia|].
 apply pass_app;[apply IH;rewrite ?Nat.pow_succ_r' in Pow;lia|];constructor.
 - unfold pair_cmd,pair_code,padded_read,plusE,ltE;rewrite Nat.pow_succ_r' in Pow;fixed_cmd.
 - apply extend_ok;lia.
Qed.
Lemma scopes_ok n top h K:32<=K->S n<=K->top<=K->2^h<=K->(S h)*n<=K->pass 8 K (PRAMScopePorts.columns n top h).
Proof.
 intros O N T;induction h as [|h IH];intros Pow Rows;cbn [PRAMScopePorts.columns].
 - constructor;[unfold initial,local_code,eqE,minusE;fixed_cmd|];constructor;[apply join_ok;lia|constructor].
 - apply pass_app;[apply IH;rewrite ?Nat.pow_succ_r' in Pow;lia|];constructor.
   + unfold advance,min_code,minE,plusE,ltE;rewrite Nat.pow_succ_r' in Pow;fixed_cmd.
   + constructor;[apply join_ok;lia|constructor].
Qed.
Theorem table_pass n w top K:32<=K->S n<=K->w<=K->top<=K->pair_bits n<=K->
 2^scan_depth n<=K->(S(scan_depth n))*n<=K->pass 308 K (tables n w top).
Proof.
 intros;unfold tables,prepare,local;apply pass_app.
 - constructor;[apply copies;lia|constructor;[apply copies;lia|constructor]].
 - apply rename_pass with (P:=8);[intros i I;unfold relocate;lia|];apply pass_app;
   [apply scopes_ok;lia|apply names_ok;lia].
Qed.
