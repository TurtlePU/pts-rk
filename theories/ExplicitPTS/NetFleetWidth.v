From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBounds NetPrecision NetStore NetScheduleBound NetWidthAnalysis NetFormWidth NetAdditive NetGain NetKernelBudget PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMScan RangeMachine.
Import ListNotations.
Definition literal_ceiling k:=match k with column op=>immediate_max(formula op)|summed n _=>2^scan_depth n|searched _ n _ _ _=>Nat.max 1 n end.
Definition gain k:=match k with column op=>multiplier(formula op)|_=>1 end.
Lemma gain_pos k:0<gain k. Proof. destruct k;unfold gain,multiplier;lia. Qed.
Lemma scans_light n p k:Forall(fun c=>additive(lane_program c))(scan_commands n p k) /\
 Forall(fun c=>constants(lane_program c)<=2^k)(scan_commands n p k).
Proof. induction k as [|k [IH L]];cbn [scan_commands];[split;constructor|rewrite !Forall_app;split;split;try assumption].
 - constructor;[cbn [add_round lane_program scan_code additive additive_expr minusE plusE ltE];tauto|constructor].
 - eapply Forall_impl;[|exact L];intros a X;change(constants(lane_program a)<=2^k)in X;change(constants(lane_program a)<=2^S k);rewrite Nat.pow_succ_r';lia.
 - constructor;[|constructor];cbn [add_round lane_program scan_code NetPrecision.constants literals minusE plusE ltE];rewrite Nat.pow_succ_r';lia. Qed.
Lemma search_light k:additive(search k)/\constants(search k)<=1.
Proof. induction k;cbn [search additive additive_expr NetPrecision.constants literals ltE minusE plusE];intuition lia. Qed.
Lemma kernel_light k scratch:(forall x,k<>column x)->Forall(fun c=>additive(lane_program c))(PRAMKernels.code scratch k)/\
 Forall(fun c=>constants(lane_program c)<=literal_ceiling k)(PRAMKernels.code scratch k).
Proof. intros NC;destruct k as [op|n p|q n key sorted dst];[exfalso;eapply NC;reflexivity|apply scans_light|].
 split;constructor;[|constructor| |constructor];cbn [bounds lane_program additive additive_expr literal_ceiling NetPrecision.constants literals];
 destruct(search_light(S(scan_depth n)));intuition lia. Qed.
Lemma one_kernel h scratch k b A B:h<=A->1<=A->A<=B->all_small B b ->safe_kernel scratch k->literal_ceiling k<2^A->
 bounded_run h b(PRAMKernels.code scratch k)(gain k*B+8*ticks k*A).
Proof. intros H One AB Small Safe Literals;destruct k as [[n dst e]|n p|q n key sorted dest].
 - eapply budget_grows;[|apply(column_bounded scratch(Put n dst e)h b A B Safe H One Small Literals)].
   change(multiplier e*B+(size e+1)*A<=multiplier e*B+8*(8*size e+4)*A);apply Nat.add_le_mono_l,Nat.mul_le_mono_r;lia.
 - set(k:=summed n p)in *;destruct(kernel_light k scratch ltac:(discriminate))as [Add Lt];pose proof(kernel_source scratch k)as Cost.
   assert(C:literal_bound(PRAMKernels.code scratch k)B)by(eapply Forall_impl;[|exact Lt];intros c X;change(constants(lane_program c)<=literal_ceiling k) in X;change(constants(lane_program c)<2^B);eapply widens;[exact AB|lia]).
   eapply budget_grows;[|exact(additive_list h _ Add B b ltac:(lia) Small C)];change(gain k)with 1;nia.
 - set(k:=searched q n key sorted dest)in *;destruct(kernel_light k scratch ltac:(discriminate))as [Add Lt];pose proof(kernel_source scratch k)as Cost.
   assert(C:literal_bound(PRAMKernels.code scratch k)B)by(eapply Forall_impl;[|exact Lt];intros c X;change(constants(lane_program c)<=literal_ceiling k) in X;change(constants(lane_program c)<2^B);eapply widens;[exact AB|lia]).
   eapply budget_grows;[|exact(additive_list h _ Add B b ltac:(lia) Small C)];change(gain k)with 1;nia. Qed.
Fixpoint product ks:=match ks with []=>1|k::tl=>gain k*product tl end.
Lemma product_pos ks:0<product ks. Proof. induction ks;cbn [product];[lia|pose proof(gain_pos a);nia]. Qed.
Lemma product_cat a b:product(a++b)=product a*product b.
Proof. induction a;cbn [product List.app];[lia|rewrite IHa;apply Nat.mul_assoc]. Qed.
Definition small_constants A ks:=Forall(fun k=>literal_ceiling k<2^A)ks.
Theorem fleet_width h scratch ks A: h<=A->1<=A->Forall(safe_kernel scratch)ks->small_constants A ks->forall b B,
 A<=B->all_small B b->bounded_run h b(command_list scratch ks)(product ks*(B+8*duration ks*A)).
Proof. intros H One;induction 1 as [|k tl S F IH];intros Literals b B AB Small.
 - unfold command_list;cbn [List.flat_map product duration fold_right];split;[cbn;lia|intros p;change(b p<=1*(B+8*0*A));specialize(Small p);lia].
 - inversion Literals as [|x xs Lit Rest];subst.
   set(C:=gain k*B+8*ticks k*A);pose proof(one_kernel h scratch k b A B H One AB Small S Lit)as T;fold C in T.
   assert(B<=C)by(unfold C;pose proof(gain_pos k);nia);set(next:=flow h b(PRAMKernels.code scratch k)).
   pose proof(IH Rest next C ltac:(lia) (proj2 T))as U;set(D:=product tl*(C+8*duration tl*A));fold D in U.
   assert(C<=D)by(unfold D;pose proof(product_pos tl);nia).
   change(command_list scratch(k::tl))with(PRAMKernels.code scratch k++command_list scratch tl).
   eapply budget_grows;[|exact(budget_app h b _ _ C D T U H1)].
   unfold D,C;change(duration(k::tl))with(ticks k+duration tl);cbn [product];pose proof(gain_pos k);nia. Qed.
