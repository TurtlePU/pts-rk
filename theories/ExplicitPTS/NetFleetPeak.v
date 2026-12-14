From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBounds NetPrecision NetStore NetScheduleBound NetWidthAnalysis NetFormWidth NetAdditive NetGain NetKernelBudget NetFleetWidth NetControllerScale NetControllerLiterals PRAMProgram PRAMState PRAMScan PRAMTables PRAMKernels PRAMController PRAMControllerBounds PRAMControllerRun.
Import ListNotations.
Definition initial_width h M:=h+word_bits(immediate_limit M)+1.
Definition main_width mode M B A:=fixed_product mode*(B+8*(schedule_fee mode*(scan_depth M+2))*A).
Definition total_width mode M B A:=product final_column*(main_width mode M B A+128*(scan_depth M+2)+8*duration final_column*A).
Lemma start_fits h M:immediate_limit M<2^initial_width h M.
Proof. unfold initial_width;eapply widens;[|apply fits_bits];lia. Qed.
Lemma positive_limit M:0<immediate_limit M. Proof. unfold immediate_limit;lia. Qed.
Lemma reduction_literal M n s u p:n<=M->Forall(fun c=>constants(lane_program c)<=immediate_limit M)(conjunction n s u p).
Proof. intro N;unfold conjunction;rewrite !Forall_app;split;[|split].
 - constructor;[|constructor];change(0<=immediate_limit M);lia.
 - destruct(scans_light n u(scan_depth n))as [_ F];eapply Forall_impl;[|exact F];intros x K;change(constants(lane_program x)<=2^scan_depth n)in K.
   change(constants(lane_program x)<=immediate_limit M);pose proof(scan_literal M n u N)as P;change(2^scan_depth n<=immediate_limit M)in P;lia.
 - constructor;[|constructor];cbn [constants literals all_cmd lane_program beforeE eqE minusE];unfold immediate_limit;lia. Qed.
Lemma reduction_additive n s u p:Forall(fun c=>additive(lane_program c))(conjunction n s u p).
Proof. unfold conjunction;rewrite !Forall_app;split;[|split];[constructor;[cbn;tauto|constructor]|apply scans_light|constructor;[cbn;tauto|constructor]]. Qed.
Lemma check_reduction M n s u p h b B:h<=B->n<=M->immediate_limit M<2^B->all_small B b->
 bounded_run h b(conjunction n s u p)(B+64*(scan_depth M+2)).
Proof. intros H N L S;apply budget_grows with(U:=B+source_size(conjunction n s u p)).
 - pose proof(reduction_source n s u p);pose proof(scan_depth_mono n M N);lia.
 - apply additive_list;auto using reduction_additive;unfold literal_bound;eapply Forall_impl;[|apply reduction_literal,N];intros x X;
   change(constants(lane_program x)<=immediate_limit M)in X;change(constants(lane_program x)<2^B);lia. Qed.
Lemma final_values M:bounded_literals M final_column.
Proof. unfold final_column;fixed_literals. Qed.
Theorem comparison_width mode n q a cap fresh steps h b B:let M:=width_limit mode n q a cap fresh steps in let A:=initial_width h M in
 let cs:=PRAMController.execute mode n q a cap fresh steps in A<=B->all_small B b->
 bounded_run h b cs(total_width mode M B A).
Proof. intros M A cs One Small;set(ks:=schedule mode n q a cap fresh steps).
 assert(H:h<A /\1<=A)by(unfold A,initial_width;lia);assert(Ceiling:immediate_limit M<2^A)by apply start_fits.
 assert(Input:n<=M /\q<=M)by(unfold M,width_limit;lia).
 destruct(pass_schedule mode n q a cap fresh steps)as [Safe [_ D]];fold ks M in D,Safe.
 assert(Lit:small_constants A ks).
 { eapply Forall_impl;[|apply(controller_literals mode n q a cap fresh steps)];intros k K;change(literal_ceiling k<=immediate_limit M)in K;
   change(literal_ceiling k<2^A);lia. }
 pose proof(fleet_width h 340 ks A ltac:(lia)ltac:(lia)Safe Lit b B One Small)as Main.
 set(U:=main_width mode M B A);assert(G:bounded_run h b(command_list 340 ks)U).
 { eapply budget_grows;[|exact Main];unfold U,main_width,ks;rewrite controller_product;apply Nat.mul_le_mono_l;fold ks;nia. }
 assert(Up:B<=U)by(unfold U,main_width;pose proof(product_pos(schedule mode 0 0 0 0 0 0));fold(fixed_product mode)in H0;nia).
 set(u:=flow h b(command_list 340 ks));set(x:=conjunction q 279 330 331);set(y:=conjunction n 277 330 332).
 assert(L:immediate_limit M<2^U)by(eapply widens;[|exact Ceiling];lia).
 pose proof(check_reduction M q 279 330 331 h u U ltac:(lia) ltac:(lia)L(proj2 G))as X;fold x in X.
 set(B1:=U+64*(scan_depth M+2));set(v:=flow h u x);fold B1 in X.
 pose proof(check_reduction M n 277 330 332 h v B1 ltac:(unfold B1;lia) ltac:(lia)
 (widens U B1 _ ltac:(unfold B1;lia)L)(proj2 X))as Y;fold y in Y.
 set(B2:=B1+64*(scan_depth M+2));set(t:=flow h v y);fold B2 in Y.
 destruct(final_pass 1 ltac:(lia))as [S [_ _]].
 assert(FinalLit:small_constants A final_column).
 { eapply Forall_impl;[|apply(final_values M)];intros k I;change(literal_ceiling k<=immediate_limit M)in I;change(literal_ceiling k<2^A);lia. }
 pose proof(fleet_width h 340 final_column A ltac:(lia)ltac:(lia)S FinalLit t B2 ltac:(unfold B2,B1;lia) (proj2 Y))as Z.
 set(W:=total_width mode M B A);assert(E:product final_column*(B2+8*duration final_column*A)=W)
 by(unfold W,total_width,B2,B1,U;f_equal;lia);rewrite E in Z.
 assert(End:B2<=W)by(rewrite <-E;pose proof(product_pos final_column);nia).
 change cs with (command_list 340 ks++x++y++command_list 340 final_column).
 eapply budget_app;[exact G|eapply budget_app;[exact X|eapply budget_app;[exact Y|exact Z|lia]|unfold B2 in End;lia]|unfold B2,B1 in End;lia]. Qed.
