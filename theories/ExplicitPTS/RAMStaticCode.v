From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState PRAMRows BankLayout GroupMachine RangeMachine RadixMachine
 PRAMNamePorts MachineRun MachinePorts NetBounds NetPrecision NetStore NetScheduleBound NetFrameWidth NetKernelBudget RAMScaledWidth.
Import ListNotations.

(** The same numerical envelope bounds immediate constants and lane
    counts. Bank numbers have a separate, fixed bound. *)
Definition regular K p:=linear_program p /\constants p<=K /\program_size p<=256*budget p.
Definition command_ok P K c:=ports_ok P c /\PRAMState.width c<=K /\regular K (lane_program c).
Definition pass P K cs:=Forall (command_ok P K) cs.
Lemma pass_app P K a b:pass P K a->pass P K b->pass P K (a++b).
Proof. apply (proj2 (Forall_app _ _ _)) || (intros A B;apply Forall_app;auto). Qed.
Lemma rename_pass P R K f cs:(forall p,p<P->f p<R)->pass P K cs->pass R K (map (rename f) cs).
Proof.
 intros M A;induction A;cbn [map];constructor;auto.
 destruct H as [[L D] [W C]];split;[split;[intros [];apply M;apply (L LeftBank)||apply (L RightBank)|apply M,D]|split;assumption].
Qed.
Ltac simple_linear:=repeat first [split|left;exact I|right;exact I|exact I].
Ltac fixed_cmd:=
 unfold command_ok,ports_ok,regular;
 split;[split;[intros [];cbn [NetStore.src left_port right_port];lia|cbn [destination];lia]|];
 split;[cbn [PRAMState.width];lia|];
 split;[simple_linear|split;[cbn [lane_program constants literals];repeat apply Nat.max_lub;lia|cbn [lane_program program_size expression_size budget PRAMProgram.expression_bound];lia]].

Lemma regular_search K r:1<=K->regular K (RangeMachine.search r).
Proof.
 intros L;induction r as [|r [X [V Z]]];[repeat split;cbn;auto;lia|].
 cbn [RangeMachine.search];split;[cbn [linear_program linear_expr ltE plusE minusE];simple_linear;exact X|].
 split;[cbn [constants literals ltE plusE minusE];repeat apply Nat.max_lub;lia|].
 cbn [program_size expression_size budget PRAMProgram.expression_bound ltE plusE minusE];lia.
Qed.
Lemma regular_probe K r:1<=K->regular K (search_code r).
Proof.
 intros L;induction r as [|r [X [V Z]]];[repeat split;cbn;auto;lia|].
 cbn [search_code];split;[cbn [linear_program linear_expr ltE plusE minusE eqE];simple_linear;exact X|].
 split;[cbn [constants literals ltE plusE minusE eqE];repeat apply Nat.max_lub;lia|].
 cbn [program_size expression_size budget PRAMProgram.expression_bound ltE plusE minusE eqE];lia.
Qed.
Lemma bounds_ok P K n m r a b d:1<=K->n<=K->m<=K->a<P->b<P->d<P->command_ok P K (bounds n m r a b d).
Proof.
 intros;destruct (regular_search K r ltac:(lia)) as [X [V Z]].
 unfold command_ok,ports_ok,regular,bounds;repeat split;try solve [intros [];cbn;lia|cbn;lia].
 all: cbn [lane_program linear_program linear_expr constants literals program_size expression_size budget PRAMProgram.expression_bound];
   first [simple_linear;exact X|repeat apply Nat.max_lub;lia|lia].
Qed.
Lemma copies P K n a d:n<=K->a<P->d<P->command_ok P K (PRAMNamePorts.copy n a d).
Proof. intros;unfold PRAMNamePorts.copy;fixed_cmd. Qed.
Lemma join_ok P K n m a b d:1<=K->n+m<=K->a<P->b<P->d<P->command_ok P K (concatenate n m a 0 b 0 d).
Proof. intros;unfold concatenate,read_word,plusE,minusE,ltE;fixed_cmd. Qed.
Lemma all_scans P K n a k:n<=K->a<P->2^k<=K->pass P K (scan_commands n a k).
Proof.
 intros N A;induction k as [|k IH];intros Cap;[constructor|];cbn [scan_commands];apply pass_app;
 [apply IH;rewrite Nat.pow_succ_r' in Cap;lia|constructor;[|constructor]].
 unfold add_round,scan_code,plusE,minusE,ltE;rewrite Nat.pow_succ_r' in Cap;fixed_cmd.
Qed.
Lemma sorts P K n a d r:1<=K->n<=K->2^scan_depth n<=K->r<=K->a<P->d<P->pass P K (sorting n a d r).
Proof.
 intros One N C R A D;induction r;[constructor|];cbn [sorting];apply pass_app;[apply IHr;lia|].
 unfold partition_pass;constructor;[unfold flags,zero_indicator,bitE;fixed_cmd|];apply pass_app;[apply all_scans;auto|].
 constructor;[|constructor];unfold scatter,scatter_code,beforeE,bitE,plusE,minusE,eqE;fixed_cmd.
Qed.
Lemma pass_linear P K cs:pass P K cs->linear_code cs.
Proof. intros A;eapply Forall_impl;[|exact A];intros c [_ [_ [H _]]];exact H. Qed.
Lemma pass_literals P K cs A:pass P K cs->K<2^A->NetAdditive.literal_bound cs A.
Proof. intros S L;eapply Forall_impl;[|exact S];intros c [_ [_ [_ [K0 _]]]];change (constants (lane_program c)<2^A);lia. Qed.
Lemma pass_source P K cs:pass P K cs->source_size cs<=266*time cs.
Proof. induction 1 as [|c tl [_ [_ [_ [_ Z]]]] H IH];cbn [source_size time];[lia|].
 assert (0<budget (lane_program c)) by (destruct (lane_program c);cbn [budget];lia);lia. Qed.
Lemma pass_fits P K cs:pass P K cs->Forall (fits P K) cs.
Proof. intros F;eapply Forall_impl;[|exact F];intros c [H [W _]];now split. Qed.
