From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun PRAMTables PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMMatrixFile PRAMRectPhysical PRAMRagged PRAMPieces PRAMProbeLevels PRAMFirst PRAMCandidate PRAMExpand PRAMChecks
 PRAMWords PRAMRangePort PRAMAtomic PRAMDescriptors PRAMOpenOwners PRAMOpenEmit PRAMOpenResult PRAMRectangle PRAMCache
 PRAMOrdinary PRAMStepCells PRAMController.
Import ListNotations.

(** The width parameter accounts for row headers, payload workers and
    every binary search domain. Formula certification erases literal
    values, so dimensions occurring inside address expressions do not
    contribute to the program length. *)
Fixpoint valid_expr b e:=match e with literal _|index=>true|load p a=>(p<?b)&&valid_expr b a
 |half a=>valid_expr b a|binary _ a c=>valid_expr b a&&valid_expr b c end.
Lemma valid_safe b e:valid_expr b e=true->safe b e.
Proof. induction e;cbn [safe valid_expr];intros H;try tauto;apply andb_true_iff in H as [X Y];split;auto;now apply Nat.ltb_lt. Qed.
Definition fee k:=match k with column op=>weight op|summed _ _=>16|searched _ _ _ _ _=>50 end.
Definition tariff ks:=fold_right (fun k a=>fee k+a) 0 ks.
Definition bounded M k:=fan k<=M /\match k with summed n _=>n<=M|searched _ n _ _ _=>n<=M|_=>True end.
Definition pass M c ks:=Forall (safe_kernel 340) ks /\Forall (fun k=>fan k<=M) ks /\duration ks<=c*(scan_depth M+2).
Lemma limit_tick M k:bounded M k->ticks k<=fee k*(scan_depth M+2).
Proof. destruct k;cbn [bounded fan ticks fee];intros [F B];try (pose proof (scan_depth_mono _ _ B));nia. Qed.
Lemma finite_pass M ks:Forall (fun k=>safe_kernel 340 k /\ bounded M k) ks->pass M (tariff ks) ks.
Proof. induction 1 as [|k ks [S B] F IH];unfold pass in *;[repeat split;auto using Forall_nil;cbn [duration tariff fold_right];lia|].
 destruct IH as [A [W D]];split;[constructor;auto|];split;[constructor;[exact (proj1 B)|exact W]|].
 change (ticks k+duration ks<=(fee k+tariff ks)*(scan_depth M+2));pose proof (limit_tick M k B);nia. Qed.
Lemma pass_cat M c d ks ls:pass M c ks->pass M d ls->pass M (c+d) (ks++ls).
Proof. intros [A [B C]] [D [E F]];split;[now apply Forall_app|];split;[now apply Forall_app|rewrite duration_cat;nia]. Qed.
Lemma pass_larger M c d ks:c<=d->pass M c ks->pass M d ks.
Proof. intros B [A [W T]];split;[exact A|];split;[exact W|nia]. Qed.
Lemma expr_worker M q p e:q<=M->p<340->valid_expr 340 e=true->safe_kernel 340 (atrow q p e) /\bounded M (atrow q p e).
Proof. intros Q P E;change ((p<340 /\safe 340 e) /\q<=M /\True);repeat split;auto using valid_safe. Qed.
Ltac per_worker:=first [apply expr_worker;[lia|lia|vm_compute;reflexivity]|
  split;[cbn [safe_kernel];intuition lia|split;cbn [fan];auto;lia]].
Ltac fixed_pass:=lazymatch goal with |-pass ?m _ ?ks=>apply (finite_pass m ks) end;repeat (apply Forall_cons;[per_worker|]);apply Forall_nil.
Lemma level_pass M q h:q<=M->h<=scan_depth M->pass M 1000 (levels q h).
Proof. intros Q H;destruct (levels_bounds q h) as [S [F D]];split;[exact S|];split;[|lia].
 eapply Forall_impl;[|exact F];cbn;lia. Qed.
Lemma pass_rectangle M q cap n:q+cap+n<=M->pass M (4000*10) (compare_rows q cap n).
Proof.
 intro Bound;split;[apply ready|];split.
 - eapply Forall_impl;[|apply fan_bound];cbn;lia.
 - unfold compare_rows;rewrite !duration_cat;change (duration (scope_result q n::expansions cap++finish q cap n)) with
     (ticks (scope_result q n)+duration (expansions cap++finish q cap n));rewrite duration_cat.
   pose proof (packing_ticks q cap);pose proof (holes_ticks q cap);pose proof (pieces_ticks cap);destruct (levels_bounds q (scan_depth n)) as [_ [_ K]];
   pose proof (constant_kernels q cap n);unfold fixed_cost in H2;
   pose proof (scan_depth_mono q M ltac:(lia));pose proof (scan_depth_mono cap M ltac:(lia));pose proof (scan_depth_mono n M ltac:(lia));lia.
Qed.
Definition query_fee:=tariff [atrow 0 235 (cell 262);atrow 0 0 (range_bit 0)]+1000.
Lemma pass_query M q n out:q<=M->n<=M->out<340->pass M query_fee (query q n out).
Proof. intros Q N Out;unfold query;change (pass M query_fee ([atrow q 235 (cell 262)]++levels q (scan_depth n)++[atrow q out (range_bit n)])).
 eapply pass_larger;[|eapply pass_cat;[fixed_pass|eapply pass_cat;[apply level_pass;auto using scan_depth_mono|fixed_pass]]].
 unfold query_fee;change (tariff [atrow 0 235 (cell 262)]+(1000+tariff [atrow 0 0 (range_bit 0)])<=tariff [atrow 0 235 (cell 262);atrow 0 0 (range_bit 0)]+1000).
 change (fee (atrow 0 235 (cell 262))+0+(1000+(fee (atrow 0 0 (range_bit 0))+0))<=fee (atrow 0 235 (cell 262))+(fee (atrow 0 0 (range_bit 0))+0)+1000);lia.
Qed.
Definition atomic_fee:=tariff (atomic_inputs 0)+(query_fee+tariff [atrow 0 0 atomic_bit]).
Lemma pass_atomic M q n out:q<=M->n<=M->out<340->pass M atomic_fee (atomic q n out).
Proof. intros;unfold atomic,atomic_fee;apply pass_cat;[fixed_pass|apply pass_cat;[apply pass_query;lia|fixed_pass]]. Qed.
Definition simple_fee:=tariff (setup 0)+(tariff (left_inputs 0)+(atomic_fee+(tariff (right_inputs 0)+
 (atomic_fee+tariff [atrow 0 273 (mul (cell 267) (mul (cell 271) (choose (cell 270) (cell 272) (lit 1))))])))).
Lemma pass_simple M q n:q<=M->n<=M->pass M simple_fee (simple_requests q n).
Proof. intros;unfold simple_fee,simple_requests;repeat (apply pass_cat;[first [apply pass_atomic;lia|fixed_pass]|]);fixed_pass. Qed.
Definition apply_fee:=tariff (candidate_fields 0)+(tariff [atrow 0 260 (half (cell 323));atrow 0 261 (cell 289);atrow 0 262 (cell 290)]+
 (query_fee+tariff [atrow 0 275 (choose (has_tag 288 1) (lit 1) (mul (has_tag 288 2) (mul (eq (bsize (cell 323)) (cell 290)) (cell 275))))])).
Lemma pass_apply M q n:q<=M->n<=M->pass M apply_fee (apply_jobs q n).
Proof. intros;unfold apply_fee,apply_jobs;repeat (apply pass_cat;[first [apply pass_query;lia|fixed_pass]|]);fixed_pass. Qed.
Definition endpoint_fee:=tariff [atrow 0 260 (last_term (cell 322));atrow 0 261 (last_term (cell 323));atrow 0 262 (load 98 (cell 260))]+
 (query_fee+tariff [atrow 0 278 (mul (cell 278) (eq (cell 262) (load 98 (cell 261))))]).
Lemma pass_endpoints M q n:q<=M->n<=M->pass M endpoint_fee (endpoints q n).
Proof. intros;unfold endpoint_fee,endpoints;repeat (apply pass_cat;[first [apply pass_query;lia|fixed_pass]|]);fixed_pass. Qed.
Definition fringe_fee:=tariff (front 0)+(query_fee+(tariff (back 0)+query_fee)).
Lemma pass_fringes M q n:q<=M->n<=M->pass M fringe_fee (fringes q n).
Proof. intros;unfold fringe_fee,fringes;repeat (apply pass_cat;[first [apply pass_query;lia|fixed_pass]|]);apply pass_query;lia. Qed.
Definition prepared_fee mode:=tariff (locate 0 mode)+(fringe_fee+(tariff [atrow 0 235 (load 98 (cell 234))]+(tariff (packing 0 0)+
 (tariff (pieces 0)+tariff [atrow 0 230 (load 96 (add (load 223 (cell 220)) (cell 221)))])))).
Lemma pass_prepared M q cap n mode:q<=M->cap<=M->n<=M->pass M (prepared_fee mode) (prepared q cap n mode).
Proof. destruct mode;intros;unfold prepared_fee,prepared;repeat (apply pass_cat;[first [apply pass_fringes;lia|fixed_pass]|]);fixed_pass. Qed.
Definition step_fee mode:=prepared_fee mode+(tariff (open_program 0 0)+
 tariff [atrow 0 277 (choose (active mode) (mul (cell 254) (mul (cell 255) (mul (cell 256) (cell 249)))) (lit 1))]).
Lemma pass_steps M q cap n mode:q<=M->cap<=M->n<=M->pass M (step_fee mode) (checked_steps q cap n mode).
Proof. destruct mode;intros;unfold step_fee,checked_steps. all: apply pass_cat;[apply pass_prepared;lia|apply pass_cat;fixed_pass]. Qed.
Lemma pass_layout M n h:let e:=scan_depth n in let q:=row_count e h in n<=M->q<=M->pass M (2500*2) (layout e h).
Proof. intros e q N Q;split;[apply (raise_ports 220);[lia|apply layout_safe]|];split.
 - pose proof (stride_pos e);unfold layout,header,coords;cbn [List.app];fixed_list;cbn [atrow fan count];unfold q,row_count in *;nia.
 - pose proof (layout_duration e h);pose proof (scan_depth_mono n M N);fold e in H0;
   pose proof (scan_depth_mono (stride e) M ltac:(unfold q,row_count in Q;nia));lia.
Qed.
Definition heads_fee:=2500*2+(tariff [atrow 0 284 (selector 0 0)]+tariff (physical_args 0)).
Lemma pass_heads M n h:let e:=scan_depth n in let q:=row_count e h in n<=M->q<=M->pass M heads_fee (heads n e h).
Proof. intros e q N Q;unfold heads,heads_fee;apply pass_cat;[exact (pass_layout M n h N Q)|apply pass_cat;fold q;fixed_pass]. Qed.
Definition table_fee:=heads_fee+(4000*10+tariff (remember_rows 0)).
Lemma pass_table M n h cap a:n<=M->row_count (scan_depth n) h+cap+a<=M->pass M table_fee (table_program n h cap a).
Proof. intros;unfold table_fee,table_program;apply pass_cat;[apply pass_heads;lia|apply pass_cat;[apply pass_rectangle;lia|fixed_pass]]. Qed.
Definition width_limit (tree_mode:bool) n q a cap fresh_cap step_cap:=
 n+q+a+cap+fresh_cap+step_cap+(if tree_mode then 0 else row_count (scan_depth n) (S (Nat.sqrt n))+3*(n+1)*S (Nat.sqrt n)).
Definition schedule_fee (mode:bool):=(if mode then 0 else table_fee)+(tariff (fresh_jobs 0)+(4000*10+
 (apply_fee+(simple_fee+(tariff (ordinary 0 0)+(endpoint_fee+(tariff [atrow 0 279 record_flag]+step_fee mode))))))).
Theorem pass_schedule mode n q a cap fresh_cap step_cap:let M:=width_limit mode n q a cap fresh_cap step_cap in
 pass M (schedule_fee mode) (schedule mode n q a cap fresh_cap step_cap).
Proof. intros M;unfold schedule_fee,schedule;apply pass_cat.
 - destruct mode;[apply finite_pass;constructor|apply pass_table;unfold M,width_limit;lia].
 - assert (B:n+q+a+cap+fresh_cap+step_cap<=M) by (unfold M,width_limit;lia).
   repeat (apply pass_cat;[first [apply pass_rectangle;lia|apply pass_apply;lia|apply pass_simple;lia|apply pass_endpoints;lia|fixed_pass]|]);apply pass_steps;lia.
Qed.
