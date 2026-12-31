From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetALU NetControl NetPropagate NetCompare NetBatch NetGates NetCircuit NetCost NetAccess NetEnv NetMemory NetVector.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
From PTSrk.ExplicitPTS Require PRAMProgram VectorMachine.
Import ListNotations.

Definition set_env {h} (s:environment h) r v := Env h (memory s)(default s)(lane_ids s)
  (fun j=>if register_slot r=?register_slot j then v else registers s j).
Lemma update_width {h} w (s:environment h) r v : env_width w s ->bounded_bits w v->env_width w (set_env s r v).
Proof. intros [M [D [L R]]] V;split;[exact M|split;[exact D|split;[exact L|]]];intro j;cbn [set_env registers];destruct (_=?_);auto. Qed.
Lemma update_values {h} (s:environment h) r v m rho f : represents s m rho -> (forall i,i<2^h ->number(read v i)=f i)->
  represents (set_env s r v) m (fun i=>PRAMProgram.setreg r (f i)(rho i)).
Proof. intros [M [L R]] V;split;[exact M|split;[exact L|]];intros j i I;destruct r,j;cbn [registers set_env PRAMProgram.setreg register_slot Nat.eqb];auto. Qed.
Fixpoint pack_fields (fields:list code) := match fields with []=>Op Drop|p::tl=>fan p (pack_fields tl) end.
Lemma pack_runs h w input fs ts : fits_wire h w input ->Forall2 (fun p y=>executes h w p input y) fs ts ->
  executes h w (pack_fields fs) input (chain ts).
Proof. intros F;induction 1;cbn [pack_fields chain];[now apply credit_drop|eapply credit_fan;eassumption]. Qed.
Definition updater r i := if register_slot r=?i then Op Right else Seq(Op Left)(project i).
Definition fresh_slots {h} (s:environment h) r (v:bank (list bool) h) i :=
  if register_slot r=?i then encode stream v else nth i (slots s) Nil.
Lemma updated_layout h (s:environment h) r v : map (fresh_slots s r v)(seq 0 10)=slots(set_env s r v).
Proof. destruct r;reflexivity. Qed.
Lemma compact_fits h w x : compact h w x ->fits_wire h w x.
Proof.
  intros [C [D V]];unfold fits_wire,wire_depth,wire_size;assert (0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia);split;[exact C|split;[lia|nia]].
Qed.
Lemma update_input h w (s:environment h) (v:bank (list bool) h) : env_width w s ->bounded_bits w v -> fits_wire h w (Cell(storage s)(encode stream v)).
Proof.
  intros W V;destruct(env_bounds _ _ _ W) as [C [D A]],(physical_words _ _ _ V) as [Cv [Dv Av]].
  unfold fits_wire,wire_depth,wire_size;split;[now constructor|cbn [height agents]].
  assert (0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia);split;[lia|nia].
Qed.
Definition rebuild r :=pack_fields(map (updater r)(seq 0 10)).
Lemma rebuild_runs h w (s:environment h) r v : env_width w s ->bounded_bits w v->
  executes h w (rebuild r)(Cell(storage s)(encode stream v))(storage(set_env s r v)).
Proof.
  intros W V;unfold storage at 2;rewrite <-updated_layout;apply pack_runs;[now apply update_input|].
  assert (G:forall i,In i (seq 0 10)->executes h w (updater r i)(Cell(storage s)(encode stream v))(fresh_slots s r v i)).
  { intros i I;unfold fresh_slots,updater;destruct (_=?_).
    - apply credit_right;now apply env_fits.
    - eapply credit_seq;[apply credit_left;apply compact_fits,physical_words,V|].
      apply select_field;[now apply env_fits|apply in_seq in I;cbn [slots length];lia]. }
  revert G;generalize (seq 0 10);intros ids;induction ids;intro G;cbn [map];constructor;[apply G;now left|apply IHids;intros;apply G;now right].
Qed.
Definition record_bits := (list bool*list bool)%type.
Definition record_node := pair_node stream stream.
Definition record_value (p:record_bits):=(number(fst p),number(snd p)).
Definition records_bounded {h} w (xs:bank record_bits h):=forall i,i<2^h ->length(fst(read xs i))<=w /\length(snd(read xs i))<=w.
Lemma record_physical {p:record_bits} w :length(fst p)<=w->length(snd p)<=w ->physical(2*w+3)(record_node p).
Proof. intros L R;destruct(stream_size(fst p)) as [Cl Al],(stream_size(snd p)) as [Cr Ar];split;unfold record_node,pair_node;[now constructor|cbn [agents];lia]. Qed.
Fixpoint compile_program w p := match p with
  | PRAMProgram.Publish a v=>zip_code (compile w a)(compile w v)
  | PRAMProgram.Assign r e tail=>Seq (fan (Op Identity)(compile w e))(Seq (rebuild r)(compile_program w tail))
  | PRAMProgram.Branch c a b=>choose_code (compile w c)(compile_program w a)(compile_program w b) end.
Fixpoint program_width w m i rho p := match p with
  | PRAMProgram.Publish a b=>expr_width w m i rho a /\expr_width w m i rho b
  | PRAMProgram.Assign r e tail=>expr_width w m i rho e /\program_width w m i (PRAMProgram.setreg r (PRAMProgram.eval m i rho e) rho) tail
  | PRAMProgram.Branch c a b=>expr_width w m i rho c /\program_width w m i rho a /\program_width w m i rho b end.
Theorem program_exact h w m p :forall (s:environment h) rho,env_width w s->represents s m rho->
  (forall i,i<2^h ->program_width w m i (rho i) p)->
  exists (out:bank record_bits h),executes h w (compile_program w p)(storage s)(encode record_node out) /\
  records_bounded w out /\ forall i,i<2^h ->record_value(read out i)=PRAMProgram.execute m i (rho i) p.
Proof.
  induction p as [a b|r e p IH|c a A b B];intros s rho W R P;cbn [program_width] in P;cbn [compile_program PRAMProgram.execute].
  - destruct(expression h w s m rho W R a ltac:(intros i I;apply(P i I))) as [x [X [Wx Ex]]].
    destruct(expression h w s m rho W R b ltac:(intros i I;apply(P i I))) as [y [Y [Wy Ey]]].
    exists(zip x y);split;[eapply credit_zip_code;[apply env_fits;exact W|exact X|exact Y]|].
    split;intros i I.
    + unfold record_bits in *;rewrite (zip_read x y i);split;[exact(Wx i I)|exact(Wy i I)].
    + unfold record_bits in *;rewrite (zip_read x y i);unfold record_value;cbn [fst snd];now rewrite Ex,Ey by auto.
  - destruct(expression h w s m rho W R e ltac:(intros i I;apply(P i I))) as [x [X [Wx Ex]]].
    destruct(IH (set_env s r x) (fun i=>PRAMProgram.setreg r (PRAMProgram.eval m i (rho i) e)(rho i))
      (update_width _ _ _ _ W Wx) (update_values _ _ _ _ _ _ R Ex) ltac:(intros i I;apply(P i I))) as [out [O Rest]].
    exists out;split;[eapply credit_seq;[eapply credit_fan;[apply env_fits;exact W|apply credit_id|exact X]|eapply credit_seq;[eapply rebuild_runs;eassumption|exact O]]|exact Rest].
  - destruct(expression h w s m rho W R c ltac:(intros i I;apply(P i I))) as [z [Z [Wz Ez]]].
    destruct(A s rho W R ltac:(intros i I;apply(P i I))) as [x [X [Wx Ex]]].
    destruct(B s rho W R ltac:(intros i I;apply(P i I))) as [y [Y [Wy Ey]]].
    destruct(credit_choice h w record_node z x y _ _ _ _ (env_fits _ _ _ W) Z X Y Wz) as [out [O Q]].
    { intros i I;split;apply record_physical;first [apply(Wx i I)|apply(Wy i I)]. }
    exists out;split;[exact O|split;intros i I;rewrite Q by auto].
    + destruct (_=?0);auto.
    + rewrite Ez by auto;destruct (_=?0);auto.
Qed.

Definition padded n p := PRAMProgram.Branch (PRAMProgram.Calc PRAMProgram.Smaller PRAMProgram.Lane(PRAMProgram.Const n))
  p (PRAMProgram.Publish PRAMProgram.Lane (PRAMProgram.Const 0)).
Definition stage_code w n p := Seq(compile_program w (padded n p))(Op Write).
Lemma padded_width h w n m p : h<w -> n<=2^h ->(forall i,i<2^h ->program_width w m i PRAMProgram.initialized p) ->
  forall i,i<2^h ->program_width w m i PRAMProgram.initialized (padded n p).
Proof.
  intros H N P i I;assert (2^h<2^w) by (apply Nat.pow_lt_mono_r;lia).
  assert (0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia).
  cbn [padded program_width expr_width PRAMProgram.eval PRAMProgram.calculate];specialize(P i I);destruct(i<?n);cbn [Nat.b2n];intuition lia.
Qed.
Lemma padded_effect n m i p : PRAMProgram.execute m i PRAMProgram.initialized (padded n p)=
  if i<?n then PRAMProgram.execute m i PRAMProgram.initialized p else (i,0).
Proof. cbn [padded PRAMProgram.execute PRAMProgram.eval PRAMProgram.calculate];destruct (i<?n);reflexivity. Qed.
Theorem stage_exact h w n m p result (s:environment h) : h<w->n<=2^h->
  env_width w s ->represents s m (fun _=>PRAMProgram.initialized) ->
  (forall i,i<2^h ->program_width w m i PRAMProgram.initialized p) ->
  PRAMProgram.legal_stage (PRAMProgram.Stage n m p result) ->
  exists (out:bank (list bool) h),executes h w (stage_code w n p)(storage s)(encode stream out) /\ bounded_bits w out /\
    forall i,i<2^h ->number(read out i)=if i<?n then result i else 0.
Proof.
  intros H N W R B [Valid Unique];destruct(program_exact h w m (padded n p) s (fun _=>PRAMProgram.initialized) W R (padded_width _ _ _ _ _ H N B)) as [rows [T [Width E]]].
  unfold PRAMProgram.write_at in Valid,Unique;cbn [PRAMProgram.lanes PRAMProgram.inputs PRAMProgram.local PRAMProgram.output] in Valid,Unique.
  assert (A:forall i,i<2^h -> number(fst(read rows i))=if i<?n then fst(PRAMProgram.execute m i PRAMProgram.initialized p) else i).
  { intros i I;pose proof(f_equal fst (E i I)) as F;rewrite padded_effect in F;destruct (i<?n);exact F. }
  assert (V:forall i,i<2^h ->number(snd(read rows i))=if i<?n then snd(PRAMProgram.execute m i PRAMProgram.initialized p) else 0).
  { intros i I;pose proof(f_equal snd (E i I)) as F;rewrite padded_effect in F;destruct (i<?n);exact F. }
  assert (Bound:forall i,i<2^h ->number(fst(read rows i))<2^h).
  { intros i I;rewrite A by auto;destruct (Nat.ltb_spec0 i n);auto;specialize(Valid i l);lia. }
  assert (Inject:forall i j,i<2^h ->j<2^h ->number(fst(read rows i))=number(fst(read rows j))->i=j).
  { intros i j I J;rewrite !A by auto;destruct (Nat.ltb_spec0 i n),(Nat.ltb_spec0 j n);eauto.
    - specialize(Valid i l);lia.
    - specialize(Valid j l);lia. }
  destruct(exclusive_write stream h w rows ltac:(intros i I;split;[apply(Width i I)|auto]) Inject) as [d [v [out [O [Q [D Work]]]]]].
  exists out;split.
  - eapply credit_seq;[exact T|]. eapply charge;[eapply op_external;[reflexivity|exact O|reflexivity]|unfold unit_span;lia|unfold unit_work;lia].
  - split;intros i I;destruct(BatchMemory.injective_onto _ _ Bound Inject i I) as [j [J Dest]];rewrite <-Dest,Q by auto.
    + apply(Width j J).
    + rewrite V,A by auto;destruct(Nat.ltb_spec0 j n).
      * specialize(Valid j l);destruct (Nat.ltb_spec0 (fst(PRAMProgram.execute m j PRAMProgram.initialized p)) n);intuition lia.
      * destruct (Nat.ltb_spec0 j n);[lia|reflexivity].
Qed.
