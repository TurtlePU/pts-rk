From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetALU NetControl NetPropagate NetBatch NetGates NetCircuit NetCost NetAccess.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
From PTSrk.ExplicitPTS Require PRAMProgram VectorMachine.
Import ListNotations.

Record environment h := Env {
  memory : PRAMProgram.source -> bank (list bool) h;
  default : PRAMProgram.source -> list bool;
  lane_ids : bank (list bool) h;
  registers : PRAMProgram.reg -> bank (list bool) h
}.
Arguments memory {_} _ _. Arguments default {_} _ _. Arguments lane_ids {_} _. Arguments registers {_} _ _.
Definition slots {h} (env:environment h) :=
  [encode stream(memory env PRAMProgram.LeftBank); encode stream(memory env PRAMProgram.RightBank);
   stream(default env PRAMProgram.LeftBank);stream(default env PRAMProgram.RightBank);
   encode stream(lane_ids env);encode stream(registers env PRAMProgram.LowReg);
   encode stream(registers env PRAMProgram.HighReg);encode stream(registers env PRAMProgram.MidReg);
   encode stream(registers env PRAMProgram.KeyReg);encode stream(registers env PRAMProgram.PivotReg)].
Definition storage {h} (s:environment h) := chain(slots s).
Definition memory_slot (s:PRAMProgram.source) := match s with PRAMProgram.LeftBank=>0|PRAMProgram.RightBank=>1 end.
Definition register_slot (r:PRAMProgram.reg) := match r with PRAMProgram.LowReg=>5|PRAMProgram.HighReg=>6
  |PRAMProgram.MidReg=>7|PRAMProgram.KeyReg=>8|PRAMProgram.PivotReg=>9 end.
Fixpoint project i := match i with 0=>Op Left|S j=>Seq (Op Right)(project j) end.
Definition env_width {h} w (s:environment h) :=
  (forall src,bounded_bits w (memory s src)) /\ (forall src,length(default s src)<=w) /\
  bounded_bits w (lane_ids s) /\ forall r,bounded_bits w(registers s r).
Definition represents {h} (s:environment h) (m:PRAMProgram.memory) (rho:nat->PRAMProgram.registers) :=
  (forall src i,VectorMachine.lookup (bmap NetAdd.number (memory s src)) (NetAdd.number(default s src)) i=m src i) /\
  (forall i,i<2^h->NetAdd.number(read(lane_ids s)i)=i) /\
  (forall r i,i<2^h->NetAdd.number(read(registers s r)i)=rho i r).

Lemma cell_bounds h w a b : fits_wire h w (Cell a b) ->fits_wire h w a /\ fits_wire h w b.
Proof.
  intros [C [D V]];inversion C;subst;cbn [height agents] in D,V;unfold fits_wire;intuition lia.
Qed.
Lemma select_field h w xs i : fits_wire h w (chain xs) ->i<length xs ->
  executes h w (project i)(chain xs)(nth i xs Nil).
Proof.
  revert xs;induction i;intros [|a xs] F I;try(cbn [length] in I;lia).
  all:try solve [cbn [length] in I;lia].
  - destruct (cell_bounds _ _ _ _ F) as [_ R];apply credit_left;exact R.
  - destruct (cell_bounds _ _ _ _ F) as [L R];eapply credit_seq;[apply credit_right;exact L|apply IHi;[exact R|cbn [length] in I;lia]].
Qed.
Definition compact h w t := copyable t /\height t<=h+w+2 /\ agents t+1<=(w+3)*2^h.
Lemma physical_words h w (t:bank (list bool) h) : bounded_bits w t-> compact h w (encode stream t).
Proof.
  intros W;destruct (bank_size_on _ stream t (w+1)) as [C [D V]].
  - intros i I;destruct (stream_size(read t i)) as [C A];unfold physical;specialize(W i I);split;[exact C|lia].
  - unfold compact;replace (w+3) with (w+1+2) by lia;intuition lia.
Qed.
Lemma physical_word h w xs : length xs<=w ->compact h w (stream xs).
Proof.
  intros L;destruct(stream_size xs) as [C A];pose proof(height_size _ C).
  assert (0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia).
  unfold compact;split;[exact C|];split;[lia|nia].
Qed.
Lemma slot_bounds h w (s:environment h) : env_width w s -> Forall (compact h w) (slots s).
Proof.
  intros [M [D [L R]]];unfold slots;repeat apply Forall_cons;auto using Forall_nil,physical_words,physical_word.
Qed.
Lemma list_size h w xs : Forall (compact h w) xs ->
  copyable(chain xs) /\ height(chain xs)<=length xs+(h+w+2)+1 /\
  agents(chain xs)<=length xs*((w+3)*2^h)+1.
Proof.
  induction 1 as [|x l X F IH];cbn [chain length height agents].
  - split;[constructor|cbn [Nat.mul];lia].
  - destruct IH as [C [D V]], X as [Ch [Dh Vh]]; split;[now constructor|]. cbn [Nat.mul];split;lia.
Qed.
Lemma env_bounds h w (s:environment h) : env_width w s ->
  copyable(storage s) /\height(storage s)<=h+w+13 /\ agents(storage s)<=10*((w+3)*2^h)+1.
Proof. intros W;destruct(list_size _ _ _ (slot_bounds _ _ _ W)) as [C [D V]];change (length(slots s)) with 10 in *;unfold storage;intuition lia. Qed.
Lemma env_fits h w (s:environment h) : env_width w s ->fits_wire h w (storage s).
Proof.
  intros W;destruct(env_bounds _ _ _ W) as [C [D V]];unfold fits_wire,wire_depth,wire_size.
  assert(0<2^h) by(pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia). split;[exact C|split;[lia|nia]].
Qed.
