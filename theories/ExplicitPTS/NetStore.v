From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetPropagate NetCompare NetBatch NetGates NetCircuit NetCost NetAccess NetEnv NetMemory NetVector NetProgram NetStage NetBounds.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
From PTSrk.ExplicitPTS Require PRAMProgram VectorMachine PRAMState.
Import ListNotations.

Record file h:=File { rows:nat->bank(list bool)h; fallback:nat->list bool }.
Arguments rows {_} _ _. Arguments fallback {_} _ _.
Definition bank_cell {h} (f:file h) i:=Cell(encode stream(rows f i))(stream(fallback f i)).
Definition file_fields {h} n (f:file h):=map (bank_cell f)(seq 0 n).
Definition packed {h} n (f:file h):=chain(file_fields n f).
Definition narrow {h} n w (f:file h):=forall p,p<n ->bounded_bits w (rows f p) /\length(fallback f p)<=w.
Definition describes {h} n (f:file h) (s:PRAMState.store):=forall p,p<n->forall i,
  VectorMachine.lookup (bmap number(rows f p))(number(fallback f p)) i=s p i.
Definition allocated n h w:=(n+2)*(2*w+10)+h+10.
Lemma fits_bank_cell h w (f:file h) p : bounded_bits w(rows f p)->length(fallback f p)<=w ->compact h (2*w+5)(bank_cell f p).
Proof.
  intros X Y;destruct(physical_words _ _ _ X) as [C [D V]],(stream_size(fallback f p)) as [Cd A];pose proof(height_size _ Cd).
  assert (0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia);unfold compact,bank_cell;split;[now constructor|cbn [height agents];split;[lia|nia]].
Qed.
Lemma file_bounds h n w (f:file h) : narrow n w f ->copyable(packed n f) /\height(packed n f)<=n+h+2*w+8 /\
  agents(packed n f)<=n*((2*w+8)*2^h)+1.
Proof.
  intros N;assert (F:Forall (compact h (2*w+5))(file_fields n f)).
  { apply Forall_forall;intros x H;unfold file_fields in H;apply in_map_iff in H as [i [<- I]];apply in_seq in I.
    apply fits_bank_cell;apply(N i ltac:(lia)). }
  destruct(list_size _ _ _ F) as [C [D V]];unfold file_fields in D,V;rewrite length_map,length_seq in D,V;unfold packed,file_fields.
  replace (2*w+5+3) with (2*w+8) in V by lia;intuition lia.
Qed.
Lemma allocated_fits h n w (f:file h) : narrow n w f ->fits_wire h (allocated n h w)(packed n f).
Proof. intro N;destruct(file_bounds _ _ _ _ N) as [C [D V]];unfold fits_wire,allocated,wire_size,wire_depth.
  assert (0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia);split;[exact C|split;[nia|nia]]. Qed.
Lemma pair_fits h n w (f:file h) (t:bank(list bool)h) : narrow n w f->bounded_bits w t->
  fits_wire h (allocated n h w)(Cell(packed n f)(encode stream t)).
Proof. intros N B;destruct(file_bounds _ _ _ _ N) as [C [D V]],(physical_words _ _ _ B) as [Ct [Dt Vt]].
  unfold fits_wire,allocated,wire_size,wire_depth;split;[now constructor|cbn [height agents]].
  assert (0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia);split;nia. Qed.
Lemma allocated_wide n h w : w<=allocated n h w.
Proof. unfold allocated;nia. Qed.
Lemma nth_field {A} (f:nat->A) n i d :i<n ->nth i (map f(seq 0 n))d=f i.
Proof. intro I;apply nth_error_nth;rewrite nth_error_map,nth_error_seq,(proj2(Nat.ltb_lt _ _) I);reflexivity. Qed.
Lemma project_bank h n w (f:file h) p :p<n->narrow n w f ->executes h (allocated n h w)(project p)(packed n f)(bank_cell f p).
Proof. intros I N;rewrite <-(nth_field (bank_cell f) n p Nil I).
  apply select_field;[now apply allocated_fits|unfold file_fields;rewrite length_map,length_seq;lia]. Qed.
Definition port_data k:=Seq(project k)(Op Left).
Definition port_default k:=Seq(project k)(Op Right).
Lemma peek_data h n w (f:file h) p :p<n->narrow n w f ->executes h (allocated n h w)(port_data p)(packed n f)(encode stream(rows f p)).
Proof. intros I N;destruct(N p I) as [B D];eapply credit_seq;[apply project_bank;eassumption|].
  apply credit_left;apply compact_fits,physical_word;pose proof(allocated_wide n h w);lia. Qed.
Lemma peek_default h n w (f:file h) p :p<n->narrow n w f ->executes h (allocated n h w)(port_default p)(packed n f)(stream(fallback f p)).
Proof. intros I N;destruct(N p I) as [B D];eapply credit_seq;[apply project_bank;eassumption|].
  apply credit_right;apply compact_fits,physical_words;intros i J;specialize(B i J);pose proof(allocated_wide n h w);lia. Qed.
Definition src c side:=match side with PRAMProgram.LeftBank=>PRAMState.left_port c|PRAMProgram.RightBank=>PRAMState.right_port c end.
Definition load c:=let l:=PRAMState.left_port c in let r:=PRAMState.right_port c in pack_fields[port_data l;port_data r;port_default l;port_default r].
Lemma load_file h n w (f:file h) c : (forall s,src c s<n)->narrow n w f->
  executes h (allocated n h w) (load c)(packed n f)(bank_input (fun s=>rows f(src c s))(fun s=>fallback f(src c s))).
Proof. intros I N;specialize(I PRAMProgram.LeftBank) as L;specialize(I PRAMProgram.RightBank) as R;
  apply pack_runs;[now apply allocated_fits|repeat apply Forall2_cons;first [apply peek_data|apply peek_default|constructor];assumption]. Qed.
Definition replace_bank {h} (f:file h) dst value:=File h (fun p=>if p=?dst then value else rows f p)
  (fun p=>if p=?dst then [] else fallback f p).
Definition new_field p dst:=if p=?dst then fan(Op Right)(Op(Literal [])) else Seq(Op Left)(project p).
Definition store_code n dst:=pack_fields(map (fun i=>new_field i dst)(seq 0 n)).
Lemma new_field_trace h n w (f:file h) t dst : narrow n w f->bounded_bits w t ->forall p,p<n->
  executes h (allocated n h w)(new_field p dst)(Cell(packed n f)(encode stream t))(bank_cell(replace_bank f dst t)p).
Proof.
  intros N B p P;unfold new_field,bank_cell,replace_bank;cbn [rows fallback];destruct (_=?_).
  - eapply credit_fan;[now apply pair_fits|apply credit_right;now apply allocated_fits|apply credit_literal;now apply pair_fits].
  - eapply credit_seq;[apply credit_left;apply compact_fits,physical_words;intros i J;specialize(B i J);pose proof(allocated_wide n h w);lia|apply project_bank;assumption].
Qed.
Lemma store_trace h n w (f:file h) t dst : narrow n w f->bounded_bits w t->
  executes h (allocated n h w)(store_code n dst)(Cell(packed n f)(encode stream t))(packed n (replace_bank f dst t)).
Proof.
  intros N B;apply pack_runs;[now apply pair_fits|unfold file_fields].
  assert (G:forall p,In p (seq 0 n)->executes h (allocated n h w)(new_field p dst)(Cell(packed n f)(encode stream t))(bank_cell(replace_bank f dst t)p)) by
    (intros p I;apply in_seq in I;apply new_field_trace;auto;lia).
  revert G;generalize(seq 0 n);intros ids;induction ids;intro G;cbn [map];constructor;[apply G;now left|apply IHids;intros;apply G;now right].
Qed.

Definition valid_command ports h w (m:PRAMState.store) c :=
  (forall s,src c s<ports) /\ PRAMState.destination c<ports /\ PRAMState.width c<=2^h /\
  (forall i,i<2^h->program_width w (PRAMState.incoming m c) i PRAMProgram.initialized (PRAMState.lane_program c)) /\
  PRAMProgram.legal_stage (PRAMState.as_stage c m).
Definition command_code ports w c :=Seq
  (fan(Op Identity)(Seq(load c)(run_stage w (PRAMState.width c)(PRAMState.lane_program c))))
  (store_code ports (PRAMState.destination c)).
Lemma outside_width m c : PRAMProgram.legal_stage (PRAMState.as_stage c m) -> forall i, PRAMState.width c<=i ->
  PRAMState.transition c m (PRAMState.destination c) i=0.
Proof.
  intros [L J] i I;unfold PRAMState.transition,PRAMState.barrier;rewrite Nat.eqb_refl.
  destruct (find _ _) as [j|] eqn:E;auto. apply find_some in E as [Bound At];apply in_seq in Bound;apply Nat.eqb_eq in At.
  specialize (L j ltac:(change(j<PRAMState.width c);lia));unfold PRAMProgram.write_at in L;cbn [PRAMState.as_stage PRAMProgram.inputs PRAMProgram.local PRAMProgram.lanes] in L;lia.
Qed.
Theorem command_exact ports h w c (m:PRAMState.store) (f:file h) : h<w ->valid_command ports h w m c ->narrow ports w f->describes ports f m->
  exists f':file h, executes h (allocated ports h w)(command_code ports w c)(packed ports f)(packed ports f') /\
    narrow ports w f' /\ describes ports f' (PRAMState.transition c m).
Proof.
  intros H [Inputs [Dest [Width [B Legal]]]] N Rep.
  set(mm:=fun side=>rows f(src c side));set(dd:=fun side=>fallback f(src c side)).
  assert (M:forall s,bounded_bits w(mm s)) by (intro s;apply(N _ (Inputs s))).
  assert (D:forall s,length(dd s)<=w) by (intro s;apply(N _ (Inputs s))).
  pose proof(initial_values h mm dd) as [_ LP].
  assert (R:represents (initialize mm dd) (PRAMState.incoming m c)(fun _=>PRAMProgram.initialized)).
  { split;[intros s i;unfold PRAMState.incoming;destruct s;apply Rep,Inputs|exact LP]. }
  destruct(stage_exact h w (PRAMState.width c) (PRAMState.incoming m c)(PRAMState.lane_program c)
    (PRAMState.transition c m (PRAMState.destination c)) (initialize mm dd) H Width (initial_width h w mm dd ltac:(lia) M D) R B Legal)
    as [out [O [Bo E]]].
  set(dst:=PRAMState.destination c);exists(replace_bank f dst out);split.
  - eapply credit_seq;[eapply credit_fan;[now apply allocated_fits|apply credit_id|eapply credit_seq;[eapply load_file;eassumption|]]|apply store_trace;assumption].
    eapply budget_widen;[apply allocated_wide|]. eapply credit_seq;[apply initial_runs;auto;lia|exact O].
  - split.
    + intros p I;cbn [replace_bank rows fallback];destruct (_=?_);[cbn;auto with arith|apply N;assumption].
    + intros p I i;cbn [replace_bank rows fallback];destruct (Nat.eqb_spec p dst) as [->|Other].
      * unfold VectorMachine.lookup,BatchMemory.fetch;destruct (Nat.ltb_spec0 i (2^h)) as [L|L].
        -- rewrite bmap_read,E by auto;destruct (Nat.ltb_spec0 i (PRAMState.width c));auto;symmetry;apply outside_width;auto;lia.
        -- cbn [number];symmetry;apply outside_width;auto;lia.
      * unfold PRAMState.transition;fold dst;rewrite (proj2(Nat.eqb_neq _ _) Other);auto.
Qed.
Fixpoint schedule ports w (cs:list PRAMState.command):=match cs with []=>Op Identity|c::tl=>Seq(command_code ports w c)(schedule ports w tl) end.
Fixpoint valid_schedule ports h w m cs:=match cs with []=>True|c::tl=>valid_command ports h w m c /\valid_schedule ports h w (PRAMState.transition c m) tl end.
Theorem schedule_exact ports h w cs :h<w -> forall (f:file h) m,narrow ports w f->describes ports f m->valid_schedule ports h w m cs->
  exists out:file h,executes h (allocated ports h w)(schedule ports w cs)(packed ports f)(packed ports out) /\
    narrow ports w out /\describes ports out (PRAMState.run cs m).
Proof.
  intros H;induction cs as [|c tl IH];intros f m N R L.
  - exists f;split;[apply credit_id|auto].
  - destruct L as [C S];destruct(command_exact ports h w c m f H C N R) as [v [V [B D]]].
    destruct(IH v _ B D S) as [out [O Q]];exists out;split;[eapply credit_seq;eassumption|exact Q].
Qed.
