From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun PRAMExpressions PRAMColumns
  GroupedRanges RangeMachine RadixMachine FrameDriver.
Import ListNotations.

(** Prefix sums and parallel binary searches alongside pointwise columns.
    A program has a data-independent command list.  Its indices, read
    addresses and search keys are ordinary register or memory words. *)
Inductive kernel:=column (op:operation)|summed (lanes dst:nat)|searched (lanes n key sorted dst:nat).
Definition code scratch k:=match k with
 |column c=>PRAMColumns.code scratch c
 |summed n p=>scan_commands n p (scan_depth n)
 |searched q n src sorted dest=>[bounds q n (S (scan_depth n)) src sorted dest] end.
Definition step k (s:store):=match k with
 |column c=>update c s
 |summed n p=>assign s p (padded n (fun i=>prefix (s p) (S i)))
 |searched q n src sorted dest=>assign s dest (padded q (fun i=>lower (S (scan_depth n)) (s sorted) (s src i) 0 n)) end.
Definition safe_kernel scratch k:=match k with column c=>allowed scratch c|summed _ p=>p<scratch
 |searched _ _ a b d=>a<scratch /\b<scratch /\d<scratch end.
Fixpoint semantics ks s:=match ks with []=>s|k::ks=>semantics ks (step k s) end.
Definition command_list scratch ks:=flat_map (code scratch) ks.
Lemma search_cell q n src sorted dst m i :let c:=bounds q n (S (scan_depth n)) src sorted dst in
 execute (incoming m c) i initialized (lane_program c)=(i,lower (S (scan_depth n)) (m sorted) (m src i) 0 n).
Proof. intro c;unfold c,bounds;cbn [lane_program execute eval];rewrite search_value;reflexivity. Qed.
Lemma scan_whole n p (m:store) i :let cs:=scan_commands n p (scan_depth n) in
 run cs m p i=padded n (fun k=>prefix (m p) (S k)) i.
Proof.
  intro cs;unfold padded;destruct (Nat.ltb_spec i n) as [I|I].
  - destruct (scan_linked n p (scan_depth n) m) as [V _];rewrite V by assumption;apply scan_inclusive;assumption.
  - unfold cs,scan_depth;cbn [scan_commands];rewrite run_app;cbn [run];change p with (destination (add_round n p (Nat.log2 n))) at 3 || idtac.
    set (c:=add_round n p (Nat.log2 n));set (old:=run _ m);
    change (transition c old (destination c) i=0);apply outside;[apply (proj1 (command_lane c old ltac:(intros;reflexivity)))|exact I].
Qed.
Theorem one_kernel scratch k m s:safe_kernel scratch k->below scratch m s->
 let cs:=code scratch k in Forall legal_stage (history cs m) /\below scratch (run cs m) (step k s).
Proof.
  destruct k as [op|n port|q n key sorted d];intros OK A cs;[apply update_correct;assumption| |].
  - destruct (scan_linked n port (scan_depth n) m) as [_ [G _]];split;[exact G|].
    intros p P i;cbn [step];unfold assign;destruct (Nat.eqb_spec port p) as [<-|Diff].
    + unfold cs,code;rewrite scan_whole;unfold padded;destruct (_<?_);auto;apply prefix_agrees;auto.
    + unfold cs,code;rewrite other_scans by auto;apply A;assumption.
  - destruct OK as [K [B D]];set (c:=bounds q n (S (scan_depth n)) key sorted d).
    destruct (command_lane c m ltac:(intros;unfold c;rewrite search_cell;reflexivity)) as [L V].
    split;[constructor;auto using Forall_nil|]. intros p P i;cbn [step];unfold assign;destruct (Nat.eqb_spec d p) as [<-|Diff].
    + unfold cs;cbn [code run];fold c;change d with (destination c);unfold padded;destruct (Nat.ltb_spec i q) as [I|I].
      * rewrite V by exact I;unfold c;rewrite search_cell;cbn [snd];rewrite (A key K);apply lower_agrees with (n:=n);auto;lia.
      * now apply outside.
    + unfold cs;cbn [code run];fold c;rewrite untouched by (unfold c;cbn [bounds destination];lia);apply A;exact P.
Qed.
Lemma kernels_run scratch ks m s:Forall (safe_kernel scratch) ks->below scratch m s->
 let cs:=command_list scratch ks in Forall legal_stage (history cs m) /\below scratch (run cs m) (semantics ks s).
Proof.
  intro H;revert m s;induction H as [|k ks K Valid IH];intros m s E cs;[split;auto using Forall_nil|].
  destruct (one_kernel scratch k m s K E) as [L B];destruct (IH _ _ B) as [Leg V].
  unfold cs,command_list;cbn [flat_map];rewrite history_app,run_app;split;[now apply Forall_app|exact V].
Qed.
Definition fan k:=match k with column op=>count op|summed n _=>n|searched q _ _ _ _=>q end.
Definition ticks k:=match k with column op=>weight op|summed n _=>16*scan_depth n|searched _ n _ _ _=>50*(scan_depth n+2) end.
Definition duration ks:=fold_right (fun k t=>ticks k+t) 0 ks.
Lemma bound_kernel scratch k:effort (code scratch k)<=fan k*ticks k /\time (code scratch k)<=ticks k.
Proof.
  destruct k as [op|n p|q n key sorted d];cbn [code ticks fan].
  - apply operation_cost.
  - pose proof (scan_charge n p (scan_depth n));nia.
  - pose proof (search_cost (S (scan_depth n)));cbn [bounds effort time width lane_program budget expression_bound];nia.
Qed.
Theorem kernel_bounds scratch cap ks:Forall (fun k=>fan k<=cap) ks->
 let cs:=command_list scratch ks in effort cs<=cap*duration ks /\time cs<=duration ks.
Proof.
  induction 1 as [|k ks K S IH];intros cs;[cbn;lia|]. cbv zeta in IH.
  unfold cs,command_list;cbn [flat_map];fold (command_list scratch ks);
  destruct (append_charge (code scratch k) (command_list scratch ks)) as [X Y];rewrite X,Y;
  pose proof (bound_kernel scratch k);change (duration (k::ks)) with (ticks k+duration ks);nia.
Qed.
