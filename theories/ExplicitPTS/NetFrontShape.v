From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun RAMFrameLanes FrameDriver RadixMachine RangeMachine
 NetBounds NetPrecision NetStore NetScheduleBound NetFiniteRun NetKernelBudget NetWidthAnalysis NetFormWidth NetAdditive NetFleetWidth NetFrameWidth NetFrameRate RAMScaledWidth.
Import ListNotations.

(** The parameters independently bound lanes, bank indices, immediate words,
    and instruction syntax including both arms of conditionals. *)
Definition row_shape lanes ports literals nodes c:=
 width c<=lanes /\left_port c<=ports /\right_port c<=ports /\destination c<=ports /\
 constants(lane_program c)<=literals /\program_size(lane_program c)<=nodes /\linear_program(lane_program c).
Definition forest_lanes h:=16*(2^h+1).
Definition forest_ports h:=1100+8*h.
Definition forest_words h:=512*(2^h+1)+2^(h+h+2).
Definition forest_nodes h:=(catalogue_cost+8*1000)*(h+1).
Definition front_row h:=row_shape(forest_lanes h)(forest_ports h)(forest_words h)(forest_nodes h).
Lemma shape_cost lanes ports K nodes cs:Forall(row_shape lanes ports K nodes)cs->
 max_width cs<=Nat.max 1 lanes /\ used_ports 0 cs<=S ports /\source_size cs<=(nodes+10)*time cs.
Proof. induction 1 as [|c tl [W [L [R [D [K0 [S0 Lin]]]]]] Rest [A [B C]]];
 cbn [max_width used_ports fold_right source_size time];[lia|].
 assert(0<budget(lane_program c))by(destruct(lane_program c);cbn [budget];lia);fold (max_width tl) (used_ports 0 tl);split;[lia|split;[lia|]];rewrite Nat.mul_add_distr_l;assert(nodes+10<=(nodes+10)*budget(lane_program c)) by nia;lia. Qed.
Lemma shape_width h lanes ports K nodes cs A B b:Forall(row_shape lanes ports K nodes)cs->
 h<=A->1<=A->A<=B->all_small B b ->K<2^A->bounded_run h b cs(B+A*time cs).
Proof. intros F H One AB Small K0;apply linear_run;try assumption.
 - unfold linear_code;eapply Forall_impl;[|exact F];intros x [_ [_ [_ [_ [_ [_ E]]]]]];exact E.
 - unfold literal_bound;eapply Forall_impl;[|exact F];intros x [_ [_ [_ [_ [E _]]]]];lia. Qed.
Lemma additive_linear_expr e:additive_expr e->linear_expr e.
Proof. induction e;cbn [additive_expr linear_expr];try tauto;destruct op;cbn [additive_expr linear_expr];tauto. Qed.
Lemma additive_linear p:additive p->linear_program p.
Proof. induction p;cbn [linear_program additive];intuition auto using additive_linear_expr. Qed.
Lemma row_scan lanes ports K count n p k:n<=lanes->p<=ports->2^k<=K->1<=K->32<=count->
 Forall(row_shape lanes ports K count)(scan_commands n p k).
Proof. intros N P;induction k;intros L One C;cbn [scan_commands];[constructor|apply Forall_app;split].
 - apply IHk;try assumption;rewrite Nat.pow_succ_r' in L;lia.
 - constructor;[|constructor];unfold row_shape;cbn [width left_port right_port destination add_round lane_program constants literals program_size expression_size linear_program linear_expr scan_code ltE minusE plusE];rewrite Nat.pow_succ_r' in L;intuition lia. Qed.
Lemma frame_linear n k:linear_program(program_for n k).
Proof. destruct k;vm_compute;tauto. Qed.
Lemma framed_shape words kind h:let n:=words/4 in scan_depth n<=h->
 Forall(front_row h)(driver words kind).
Proof. intros n H;unfold driver;fold n;change(Forall(front_row h)(prepared n kind++scan_commands n 4 (scan_depth n)++[finish words n])).
 assert(N:n<=2^h)by(eapply Nat.le_trans;[apply covers|apply Nat.pow_le_mono_r;lia]).
 assert(V:1<=2^h)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
 assert(Num:catalogue_cost<=forest_nodes h /\ 32<=forest_nodes h)by(unfold forest_nodes;nia).
 rewrite !Forall_app;split;[|split].
 - assert(S:source_size(prepared n kind)=catalogue_cost)by(destruct kind;reflexivity).
   assert(P:forall c,In c(prepared n kind)->program_size(lane_program c)<=catalogue_cost).
   { intros c I;rewrite <-S;clear S;induction(prepared n kind)as [|x tl IH];cbn in I;[contradiction|cbn [source_size];destruct I as [<-|I];[lia|specialize(IH I);lia]]. }
   assert(L:Forall(fun c=>linear_program(lane_program c))(prepared n kind)).
   { unfold prepared,columns;cbn [List.app];repeat apply Forall_cons;try apply Forall_nil;[vm_compute;tauto|cbv;tauto|cbv;tauto|apply frame_linear]. }
   apply Forall_forall;intros c I;destruct(proj1(Forall_forall _ _)(pre_limits n kind)c I)as [K [_ [W [Src D]]]];
   pose proof(Src LeftBank)as Left;pose proof(Src RightBank)as Right;change(left_port c<6)in Left;change(right_port c<6)in Right;
   specialize(P c I);pose proof(proj1(Forall_forall _ _)L c I)as G;unfold front_row,row_shape,forest_ports,forest_lanes,forest_words;intuition lia.
 - apply row_scan;unfold forest_lanes,forest_ports,forest_words;try lia;assert(2^scan_depth n<=2^h)by(apply Nat.pow_le_mono_r;lia);lia.
 - constructor;[|constructor];unfold front_row,row_shape,finish;destruct(_=?0),n;cbn [width left_port right_port destination lane_program result_code constants literals linear_program linear_expr program_size expression_size eqE];unfold forest_lanes,forest_ports,forest_words;intuition lia. Qed.
