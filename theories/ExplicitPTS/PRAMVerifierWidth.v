From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdditive NetWidthAnalysis NetFleetWidth NetFleetPeak NetControllerScale NetControllerLiterals NetFormWidth
 NetKernelBudget NetScheduleBound NetFiniteRun NetFrameWidth NetStore PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMKernels PRAMControllerBounds
 PRAMControllerRun PRAMControllerRate PRAMController PRAMFleetDriver RAMEraseDriver RAMEraseRates RequestLayout RequestMachine
 PRAMRequestWidth PRAMNamedShape PRAMFinalGate PRAMNamedVerifier PRAMGated.
Import ListNotations.

Definition width_limit mode n:=PRAMControllerBounds.width_limit mode n (RequestLayout.lanes mode n) (size_for n) (10*(n+1)) (10*(n+1)) n.
Definition ports mode M:=341+RequestMachine.budget mode+port_limit mode M+PRAMFinalGate.cost mode.
Definition text_size mode M:=8*RequestMachine.budget mode+(8*schedule_fee mode+128+8*tariff final_column)*(scan_depth M+2)+8*PRAMFinalGate.cost mode.
Lemma limits mode n:let m:=width_limit mode n in
 m+1<=48*(n+1)*width_factor mode n /\scan_depth m+2<=10+2*scan_depth (n+1).
Proof. apply PRAMControllerRate.controller_dimensions;try apply Nat.le_refl;[destruct mode;cbn [RequestLayout.lanes];lia|apply padded_bound]. Qed.
Lemma within_allocations p N cs answer:used_ports answer cs<=p->max_width cs<=N->Forall (NetKernelBudget.fits p N) cs.
Proof. induction cs as [|c tl IH];[constructor|];cbn [used_ports max_width fold_right];fold (used_ports answer tl) (max_width tl);
 intros Port Lane;constructor;[split;[split;[intros [];cbn [NetStore.src];lia|lia]|lia]|apply IH;lia]. Qed.
Theorem shape mode n:let M:=width_limit mode n in let cs:=PRAMGated.program mode n in
 Forall (NetKernelBudget.fits (ports mode M) (M+1)) cs /\source_size cs<=text_size mode M.
Proof.
 intros M cs;set (q:=RequestLayout.lanes mode n);set (cap:=10*(n+1));set (ar:=size_for n);
 set (r:=RequestMachine.program mode n);set (c:=PRAMFleetDriver.program mode n);set (g:=PRAMFinalGate.program mode);
 destruct (request_shape mode n) as [R A];fold q r in R,A;destruct (gate_shape mode) as [G E];fold g in G,E;
 destruct (NetKernelBudget.controller_dimensions mode n q ar cap cap n) as [CP CL];change (used_ports 333 c<=port_limit mode M) in CP;change (max_width c<=M+1) in CL;
 pose proof (NetKernelBudget.source_program mode n q ar cap cap n) as Z;change (source_size c<=(8*schedule_fee mode+128+8*tariff final_column)*(scan_depth M+2)) in Z;
 assert (Q:q<=M) by (unfold M,width_limit,PRAMControllerBounds.width_limit;fold q;lia).
 assert (P:341<=port_limit mode M) by (unfold port_limit;lia).
 change cs with ((r++c)++g);split.
 - rewrite !Forall_app;split;[split|].
   + eapply Forall_impl;[|exact R];intros k;apply widen_fits;unfold ports;lia.
   + apply (within_allocations _ _ _ 333);[eapply Nat.le_trans;[exact CP|unfold ports;lia]|exact CL].
   + eapply Forall_impl;[|exact G];intros k;apply widen_fits;unfold ports;lia.
 - rewrite !source_app;unfold text_size;lia.
Qed.
Definition request_width mode A B:=product (phases mode 0)*(B+8*RequestMachine.budget mode*A).
Definition result_width mode M A B:=let C:=total_width mode M (request_width mode A B) A in
 product (gate mode)*(C+8*PRAMFinalGate.cost mode*A).
Lemma grows mode M B A:B<=total_width mode M B A.
Proof. unfold total_width,main_width;pose proof (product_pos final_column) as F;
 pose proof (product_pos (schedule mode 0 0 0 0 0 0)) as S;fold (fixed_product mode) in S;
 set (x:=8*(schedule_fee mode*(scan_depth M+2))*A);set (z:=fixed_product mode*(B+x));
 assert (B<=z) by (unfold z;clear -S;nia);clear S;clearbody z;nia. Qed.
Theorem precision mode n h b B:let M:=width_limit mode n in let A:=initial_width h M in
 A<=B->all_small B b->bounded_run h b (PRAMGated.program mode n) (result_width mode M A B).
Proof.
 intros M A AB Small;set (r:=RequestMachine.program mode n);set (c:=PRAMFleetDriver.program mode n);set (g:=PRAMFinalGate.program mode);
 set (RB:=request_width mode A B);set (CB:=total_width mode M RB A);set (GB:=result_width mode M A B);
 assert (Big:immediate_bound n<=immediate_limit M) by (unfold immediate_bound,immediate_limit,M,width_limit,PRAMControllerBounds.width_limit;lia).
 assert (H:h<=A /\1<=A) by (unfold A,initial_width;lia).
 pose proof (start_fits h M) as C;fold A in C;pose proof (request_precision mode n h b A B (proj1 H) (proj2 H) (Nat.le_lt_trans _ _ _ Big C) AB Small) as R;
 fold r RB in R;assert (BR:B<=RB) by (unfold RB,request_width;pose proof (product_pos (phases mode 0));nia).
 set (s:=flow h b r);pose proof (comparison_width mode n (RequestLayout.lanes mode n) (size_for n) (10*(n+1)) (10*(n+1)) n h s RB ltac:(change (A<=RB);lia) (proj2 R)) as Main;
 change (bounded_run h s c CB) in Main;assert (BC:RB<=CB) by apply grows.
 set (t:=flow h s c);pose proof (gate_precision mode h t A CB (proj1 H) (proj2 H) ltac:(eapply Nat.le_lt_trans;[|exact C];unfold immediate_limit;lia) ltac:(lia) (proj2 Main)) as G;
 change (bounded_run h t g GB) in G;assert (CG:CB<=GB) by (unfold GB,result_width;fold RB CB;pose proof (product_pos (gate mode));nia).
 change (bounded_run h b ((r++c)++g) GB);apply budget_app with (U:=CB);[apply budget_app with (U:=RB);assumption|rewrite flow_app;exact G|exact CG].
Qed.
