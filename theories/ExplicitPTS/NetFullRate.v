From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMTables PRAMControllerRate PRAMTreePrecision PRAMTreeFrontWidth PRAMTreeScopeWidth
 PRAMVerifierWidth PRAMGated RAMCompactPreparation RAMPreparedRates RAMEraseNet TreeDriver TreeScopeDriver
 NetRateAlgebra NetFullRun NetPipelineBudget NetFrontShape NetPrepShape NetFrontRates NetComparisonRate NetBounds NetFiniteRun NetScheduleBound NetStore NetKernelBudget NetWidthAnalysis NetFleetPeak.
Import ListNotations.
Definition program mode z:=NetPipelineBudget.raw mode (words z)(bits z).
Definition bank_h mode z:=bank_height(height z)(program mode z).
Definition geometry mode z:=overall mode(records z)(bits z)(bank_h mode z)(bits z).
Lemma shape_small c:small c (fun z=>scan_depth(records z)) /\ small c bits /\small c (fun z=>RAMCompactPreparation.time_bound(records z)(bits z)).
Proof. assert(K:forall z,scan_depth(records z)<=scale z)by(intro z;unfold scale;pose proof(scan_depth_mono(records z)(records z+1)ltac:(lia));lia).
 split;[eapply cut;[apply unit|intros;apply K]|split].
 - exists c,1;intros z [F _];unfold scale;pose proof(scan_depth_mono(records z)(records z+1)ltac:(lia));cbn [Nat.pow];nia.
 - exists(RAMPreparedRates.coefficient c),3;intros z [F _];destruct(RAMPreparedRates.budget_rates(records z)(bits z)c F)as [T _];eapply Nat.le_trans;[exact T|];apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;unfold scale;pose proof(scan_depth_mono(records z)(records z+1)ltac:(lia));lia. Qed.
Lemma count_wide c mode:wide c mode(fun z=>words z+1).
Proof. eapply wide_cut with(g:=fun z=>(records z+1)*4);[apply wide_mul;[apply wide_records|apply fixed]|].
 intros z _;unfold records;pose proof(Nat.div_mod(words z)4 ltac:(lia));pose proof(Nat.mod_upper_bound(words z)4 ltac:(lia));lia. Qed.
Lemma input_wide c mode:wide c mode(fun z=>2^height z).
Proof. eapply wide_cut with(g:=fun z=>(words z+1)*2);[apply wide_mul;[apply count_wide|apply fixed]|];intros z [_ H];lia. Qed.
Lemma input_height c:small c height.
Proof. eapply cut;[apply(log_wide c true _ (input_wide c true))|intros z _;cbn beta;now rewrite Nat.log2_up_pow2 by lia]. Qed.
Lemma compare_depth c mode:small c(fun z=>scan_depth(PRAMVerifierWidth.width_limit mode(records z))).
Proof. exists 4,1;intros z _;pose proof(proj2(PRAMVerifierWidth.limits mode(records z)));unfold scale;cbn [Nat.pow];lia. Qed.
Lemma compare_literals c mode:small c(fun z=>word_bits(NetControllerLiterals.immediate_limit(PRAMVerifierWidth.width_limit mode(records z)))).
Proof. eapply cut with(g:=fun z=>scan_depth(PRAMVerifierWidth.width_limit mode(records z))+8);[apply adding;[apply compare_depth|apply fixed]|intros;cbn beta;apply literal_bits]. Qed.
Ltac tame:=lazymatch goal with
 | |- small ?c (fun z=>scan_depth(records z))=>exact(proj1(shape_small c))
 | |- small ?c (fun z=>bits z)=>exact(proj1(proj2(shape_small c)))
 | |- small ?c (fun z=>RAMCompactPreparation.time_bound(records z)(bits z))=>exact(proj2(proj2(shape_small c)))
 | |- small ?c (fun _=>?k)=>apply(fixed c k)
 | |- small ?c (fun z=>@?a z+@?b z)=>apply (adding c a b);tame
 | |- small ?c (fun z=>@?a z*@?b z)=>apply (multiplying c a b);tame
 | |- small ?c (fun z=>Nat.max(@?a z)(@?b z))=>apply (maximum c a b);tame
 | |- small ?c (fun z=>@?a z^?d)=>apply (raised c a d);tame
 | |- small ?c (fun z=>S(@?a z))=>apply(adding c (fun _=>1) a);tame
 | |- ?G=>first [assumption|idtac "MISSING" G;fail 100] end.
Lemma front_wide c mode:wide c mode(fun z=>forest_lanes(scan_depth(records z))) /\wide c mode(fun z=>stage_lanes(records z)(bits z)).
Proof. assert(R:=wide_records c mode);assert(F:wide c mode(fun z=>forest_lanes(scan_depth(records z)))).
 { eapply wide_cut with(g:=fun z=>(records z+1)*48);[apply wide_mul;[exact R|apply fixed]|intros z _;unfold forest_lanes;pose proof(double_cap(records z));lia]. }
 split;[exact F|unfold stage_lanes;apply wide_plus;[exact F|]].
 eapply wide_cut with(g:=fun z=>((64+(4+bits z))+(records z+1))+(records z+1)*(36*(scan_depth(records z)+8))).
 - apply wide_plus;[apply wide_plus;[apply any_small;tame|exact R]|apply wide_mul;[exact R|tame]].
 - intros z _;cbn beta;pose proof(envelope_rate(records z)(4+bits z));nia. Qed.
Lemma compare_lanes c mode:wide c mode(fun z=>PRAMVerifierWidth.width_limit mode(records z)+1).
Proof. eapply wide_cut with(g:=fun z=>base mode z*48);[apply wide_mul;[apply wide_base|apply fixed]|intros z _;unfold base;pose proof(proj1(PRAMVerifierWidth.limits mode(records z)));nia]. Qed.
Lemma allocated_lanes c mode h:wide c mode(fun z=>NetPipelineBudget.lanes(overall mode(records z)(bits z)(h z)(bits z))).
Proof. destruct(front_wide c mode)as [F Erase];pose proof(wide_records c mode)as R;pose proof(compare_lanes c mode)as C;
 destruct mode;cbn [overall frontbound tree_bound compact_bound mark_bound scope_bound final_bound NetPipelineBudget.add NetPipelineBudget.lanes];
 try unfold PRAMTreeFrontWidth.lanes;
 let rec wide:=first[assumption|lazymatch goal with
 | |- NetRateAlgebra.wide ?c ?m (fun z=>@?a z+@?b z)=>apply(wide_plus c m a b);wide
 | |- NetRateAlgebra.wide ?c ?m (fun z=>4*(records z+1))=>eapply wide_cut with(g:=fun z=>(records z+1)*4);[apply wide_mul;[exact R|apply fixed]|intros;cbn beta;lia]
 | |- NetRateAlgebra.wide ?c ?m (fun z=>S(records z))=>eapply wide_cut;[exact R|intros;cbn beta;lia] end] in wide. Qed.
Lemma allocation c mode:wide c mode(fun z=>max_width(program mode z)).
Proof. eapply wide_cut with(g:=fun z=>NetPipelineBudget.lanes(overall mode(records z)(bits z)0(bits z))+1);[apply wide_plus;[apply(allocated_lanes c mode(fun _=>0))|apply any_small,fixed]|].
 intros z _;set(s:=overall mode(records z)(bits z)0(bits z));pose proof(measured_pipeline mode(words z)(bits z)0(bits z)(fun _=>bits z)ltac:(intro j;apply Nat.le_refl))as [F _];change(Forall(fits(NetPipelineBudget.banks s)(NetPipelineBudget.lanes s))(program mode z))in F;
 destruct(allocated_dimensions (335+NetPipelineBudget.banks s)(NetPipelineBudget.lanes s+1)(program mode z)334 ltac:(lia) ltac:(lia) ltac:(eapply Forall_impl;[|exact F];intros x;apply widen_fits;lia))as [_ W];exact W. Qed.
Lemma height_small c mode:small c(bank_h mode).
Proof. eapply cut with(g:=fun z=>Nat.log2_up(max_width(program mode z))+height z);[apply adding;[apply(log_wide c mode),allocation|apply input_height]|intros;unfold bank_h,bank_height;lia]. Qed.
Lemma capacity_wide c mode:wide c mode(fun z=>2^bank_h mode z).
Proof. eapply wide_cut with(g:=fun z=>(max_width(program mode z)+1)*2+2^height z).
 - apply wide_plus;[apply wide_mul;[apply wide_plus;[apply allocation|apply any_small,fixed]|apply fixed]|apply input_wide].
 - intros z _;unfold bank_h,bank_height;set(x:=max_width(program mode z));set(h:=Nat.log2_up x);pose proof(padded_capacity x)as P;fold h in P;
   destruct(Nat.le_decidable h(height z))as [L|L];[replace(h-height z+height z)with(height z)by lia|replace(h-height z+height z)with h by lia];lia. Qed.
Ltac reduce_geometry:=unfold geometry;
 cbn [overall frontbound tree_bound mark_bound scope_bound compact_bound final_bound NetPipelineBudget.add
 NetPipelineBudget.banks NetPipelineBudget.nodes NetPipelineBudget.peak];
 unfold PRAMTreeFrontWidth.ports,stage_ports,forest_ports,PRAMVerifierWidth.ports,port_limit,
 PRAMTreeFrontWidth.load_size,PRAMTreeFrontWidth.frame_time,PRAMTreePrecision.moving_size,forest_nodes,
 PRAMVerifierWidth.text_size,literal_width,initial_width,PRAMTreeFrontWidth.peak,PRAMTreePrecision.moving_width,
 PRAMTreeScopeWidth.limit,PRAMVerifierWidth.result_width,PRAMVerifierWidth.request_width,total_width,main_width,TreeDriver.rate;unfold PRAMTreeFrontWidth.frame_time.
Lemma regular_geometry c mode:small c(fun z=>NetPipelineBudget.banks(geometry mode z)) /\small c(fun z=>NetPipelineBudget.nodes(geometry mode z)) /\
 small c(fun z=>NetPipelineBudget.peak(geometry mode z)).
Proof. pose proof(height_small c mode)as H;destruct(shape_small c)as [K [B T]];pose proof(compare_depth c mode)as D;pose proof(compare_literals c mode)as V;
 destruct mode;repeat split;reduce_geometry;tame. Qed.
Lemma syntax_small c mode:small c(fun z=>source_size(program mode z)).
Proof. eapply cut;[exact(proj1(proj2(regular_geometry c mode)))|];intros z _;
 pose proof(measured_pipeline mode(words z)(bits z)(bank_h mode z)(bits z)(fun _=>bits z)ltac:(intro j;apply Nat.le_refl))as [_ [S _]];exact S. Qed.
Lemma allocated_ports c mode:small c(fun z=>used_ports 334(program mode z)).
Proof. eapply cut with(g:=fun z=>335+NetPipelineBudget.banks(geometry mode z));[apply adding;[apply fixed|apply regular_geometry]|].
 intros z _;set(s:=geometry mode z);pose proof(measured_pipeline mode(words z)(bits z)(bank_h mode z)(bits z)(fun _=>bits z)ltac:(intro j;apply Nat.le_refl))as [F _];
 change(Forall(fits(NetPipelineBudget.banks s)(NetPipelineBudget.lanes s))(program mode z))in F;
 destruct(allocated_dimensions (335+NetPipelineBudget.banks s)(NetPipelineBudget.lanes s+1)(program mode z)334 ltac:(lia) ltac:(lia) ltac:(eapply Forall_impl;[|exact F];intros x;apply widen_fits;lia))as [P _];exact P. Qed.
Definition charge mode z:=let cs:=program mode z in let h:=bank_h mode z in let p:=used_ports 334 cs in
 rounds_bound p h (width_budget mode(records z)(bits z)h) cs.
Lemma charge_small c mode:small c (charge mode).
Proof. pose proof(allocated_ports c mode)as P;pose proof(height_small c mode)as H;pose proof(syntax_small c mode)as S;
 assert(L:small c(fun z=>length(program mode z)))by(eapply cut;[exact S|intros;cbn beta;apply commands_count]);
 pose proof(proj2(proj2(regular_geometry c mode)))as W;destruct(shape_small c)as [D [B T]];
 unfold charge,rounds_bound,code_bound,overhead,allocated,width_budget;fold geometry;tame. Qed.
Theorem balanced_rate mode c:exists C d,forall ws bits h t,let z:=Size(length ws)bits h in admissible c z->
 NetWords.regular h t->NetWords.words t=map NetBits.stream ws++repeat NetWords.Blank(2^h-length ws)->Forall(fun x:list bool=>length x<=bits)ws->
 exists out r v,NetCircuit.runs(NetCircuit.Begin(checker mode(length ws)bits h)t)r v(NetBits.stream out) /\(NetAdd.number out=0 \/NetAdd.number out=1) /\
 (NetAdd.number out=1<->verdict mode(map NetAdd.number ws)) /\r<=C*scale z^d /\ v<=base mode z*(C*scale z^d).
Proof. destruct(charge_small c mode)as [K [d T]];destruct(wide_mul c mode _ _ (capacity_wide c mode)(charge_small c mode))as [Q [p U]];
 exists(K+Q),(d+p);intros ws bits h t z A R E F;destruct(checked_pipeline mode ws bits h t R E F)as [out [r [v [Go [D [Ok [Rd Work]]]]]]];
 change(r<=charge mode z)in Rd;change(v<=charge mode z*2^bank_h mode z)in Work;exists out,r,v;split;[exact Go|split;[exact D|split;[exact Ok|]]];
 specialize(T z A);specialize(U z A);cbn beta in U;pose proof(positive_scale z)as Pos;split.
 - eapply Nat.le_trans;[exact Rd|eapply Nat.le_trans;[exact T|apply Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_r;lia]]].
 - rewrite Nat.mul_comm in Work;eapply Nat.le_trans;[exact Work|eapply Nat.le_trans;[exact U|apply Nat.mul_le_mono_l,Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_r;lia]]]. Qed.
