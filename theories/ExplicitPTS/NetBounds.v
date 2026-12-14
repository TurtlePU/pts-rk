From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetControl NetPropagate NetBatch NetGates NetCircuit NetCost NetAccess NetEnv NetVector NetProgram NetStage.
From PTSrk.ExplicitPTS Require PRAMProgram.
Import ListNotations.

Fixpoint expression_size e :=match e with PRAMProgram.Const _|PRAMProgram.Lane|PRAMProgram.Var _=>1
  |PRAMProgram.Half a|PRAMProgram.ReadAt _ a=>S(expression_size a)
  |PRAMProgram.Calc _ a b=>1+expression_size a+expression_size b
  |PRAMProgram.Select c a b=>1+expression_size c+expression_size a+expression_size b end.
Fixpoint program_size p :=match p with PRAMProgram.Publish a b=>1+expression_size a+expression_size b
  |PRAMProgram.Assign _ e tail=>1+expression_size e+program_size tail
  |PRAMProgram.Branch c a b=>1+expression_size c+program_size a+program_size b end.
Lemma projection_cost i : instructions(project i)=1+2*i.
Proof. induction i;cbn [instructions project];lia. Qed.
Lemma expression_cost w e : instructions(compile w e)<=50*expression_size e.
Proof.
  induction e;cbn [compile expression_size];unfold choose_code,zip_code,fan;cbn [instructions];rewrite ?projection_cost;try lia.
  - destruct r;cbn;lia.
  - destruct s;cbn [memory_slot];lia.
Qed.
Lemma program_cost w p : instructions(compile_program w p)<=500*program_size p.
Proof.
  induction p as [a b|r e p IH|c a A b B];cbn [compile_program program_size];unfold choose_code,zip_code,fan;cbn [instructions].
  - pose proof(expression_cost w a);pose proof(expression_cost w b);lia.
  - assert (instructions(rebuild r)<=400) by (destruct r;vm_compute;lia). pose proof(expression_cost w e);lia.
  - pose proof(expression_cost w c);lia.
Qed.
Lemma stage_code_bound w n p : instructions(run_stage w n p)<=500*(program_size p+10).
Proof. unfold run_stage,stage_code;cbn [instructions];pose proof(program_cost w (padded n p)). cbn [padded program_size expression_size] in H.
  assert (instructions initialize_code<=300) by (vm_compute;lia);lia.
Qed.
Definition overhead h w:=2000*(h+w+20)^3.
Lemma sort_at most k j : j+1<=most -> k+1<=most ->
  sort_span k j<=30*most^3 /\ sort_work k j<=30*most^3*2^j.
Proof.
  intros H K;destruct(sort_budget k j) as [D V].
  assert ((j+1)*(j+1)*(4*j+5*k+18)<=most*most*(30*most)) as X by (repeat apply Nat.mul_le_mono;lia).
  assert ((j+1)*(j+1)*(5*k+20)<=most*most*(30*most)) as Y by (repeat apply Nat.mul_le_mono;lia).
  replace (30*most^3) with (most*most*(30*most)) by (cbn [Nat.pow];nia);split;[lia|].
  eapply Nat.le_trans;[|apply Nat.mul_le_mono_r;exact Y];lia.
Qed.
Lemma propagation_at most k j : j+3<=most -> k<=2*most+5 ->10<=most ->
  depth k j<=20*most^3 /\ work k j<=40*most^2*2^j.
Proof.
  intros H K M;destruct(propagation_budget k j) as [D V];unfold unit_cost in D,V.
  assert ((j+1)*(j+3)*(3*k+8+10)<=most*most*(20*most)) as X by (repeat apply Nat.mul_le_mono;lia).
  assert ((j+1)*(4*(3*k+8)+10)<=most*(40*most)) as Y by (apply Nat.mul_le_mono;lia).
  replace (20*most^3) with (most*most*(20*most)) by (cbn [Nat.pow];nia);replace (40*most^2) with (most*(40*most)) by (cbn [Nat.pow];nia).
  split;[lia|eapply Nat.le_trans;[|apply Nat.mul_le_mono_r;exact Y];lia].
Qed.

Theorem unit_budget h w : unit_span h w<=overhead h w /\ unit_work h w<=overhead h w*2^h.
Proof.
  set (q:=h+w+20);set(k:=w+h+1);set(W:=2^h).
  assert (Wpos:0<W) by (unfold W;pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia).
  assert (Hq:h+10<=q /\ w+10<=q /\ k+10<=q /\ 20<=q) by (unfold q,k;lia).
  destruct(sort_at q w h ltac:(lia) ltac:(lia)) as [S0 T0].
  destruct(sort_at q (S k) (S h) ltac:(lia) ltac:(lia)) as [S1 T1].
  destruct(sort_at q k (S h) ltac:(lia) ltac:(lia)) as [S2 T2].
  destruct(propagation_at q (2*k+5) (S h) ltac:(lia) ltac:(lia) ltac:(lia)) as [P T].
  unfold unit_span,unit_work,wire_size,wire_depth,NetCost.lane_cost,fetch_span,fetch_work,access_span,access_work,
    span_bound,work_bound,payload_bound,entry_bound,NetBatch.lane_cost,arithmetic_bound,overhead.
  fold k q;rewrite !(Nat.pow_succ_r' 2 h) in T1,T2,T |- *;fold W in T0,T1,T2,T |- *.
  assert (sq:q<=q^2) by (cbn [Nat.pow];nia).
  assert (cu:q^2<=q^3) by (cbn [Nat.pow];nia).
  assert (pr1:(h+1)*(3*(w+1)+6)<=10*q^2) by (replace (10*q^2) with (q*(10*q)) by (cbn [Nat.pow];nia);apply Nat.mul_le_mono;lia).
  assert (pr2:(h+1)*(3*(h+1)+9)<=10*q^2) by (replace (10*q^2) with (q*(10*q)) by (cbn [Nat.pow];nia);apply Nat.mul_le_mono;lia).
  assert (pr3:(h+1)*(10*k+30)<=12*q^2) by (replace (12*q^2) with (q*(12*q)) by (cbn [Nat.pow];nia);apply Nat.mul_le_mono;lia).
  assert (alu:(w+1)*(30*w+60)<=30*q^2) by (replace (30*q^2) with (q*(30*q)) by (cbn [Nat.pow];nia);apply Nat.mul_le_mono;lia).
  split.
  - clear T T0 T1 T2;lia.
  - assert (large:100*q<=100*q^3) by lia.
    assert (pw:q^2*W<=q^3*W) by (apply Nat.mul_le_mono_r;lia).
    assert (qw:q*W<=q^3*W) by (apply Nat.mul_le_mono_r;lia).
    assert (aw:((w+1)*(30*w+60))*W<=(30*q^2)*W) by (apply Nat.mul_le_mono_r;lia).
    assert (hW:h*W<=q*W) by (apply Nat.mul_le_mono_r;lia).
    assert (wW:w*W<=q*W) by (apply Nat.mul_le_mono_r;lia).
    assert (kW:k*W<=q*W) by (apply Nat.mul_le_mono_r;lia).
    assert (Wq:W<=q*W) by (rewrite <- Nat.mul_1_l at 1;apply Nat.mul_le_mono_r;lia).
    assert (qW:q<=q*W) by (rewrite <-Nat.mul_1_r at 1;apply Nat.mul_le_mono_l;lia).
    assert (kq:k<=q) by lia. clear S0 S1 S2 P large pr1 pr2 pr3 Hq alu cu sq.
    set (c:=q^3) in *;set(s:=q^2) in *;clearbody c s q k W.

    nia.
Qed.
Corollary stage_trace_bound h w n p x y : executes h w (run_stage w n p) x y ->
  exists d v,NetCircuit.runs (Begin(run_stage w n p)x) d v y /\
    d<=500*(program_size p+10)*overhead h w /\ v<=500*(program_size p+10)*(overhead h w*2^h).
Proof. intros [d [v [T [D V]]]];exists d,v;split;[exact T|].
  destruct(unit_budget h w) as [S U];pose proof(stage_code_bound w n p);split;
  eapply Nat.le_trans;[eassumption|apply Nat.mul_le_mono;assumption|eassumption|apply Nat.mul_le_mono;assumption]. Qed.

Ltac monotone := first [assumption|reflexivity|apply Nat.add_le_mono;monotone|apply Nat.mul_le_mono;monotone|lia].
Lemma merge_monotone w v h :w<=v ->merge_span w h<=merge_span v h /\merge_work w h<=merge_work v h.
Proof. intro W;induction h as [|h [S0 T]];cbn [merge_span merge_work];split;monotone. Qed.
Lemma sort_monotone w v h :w<=v ->sort_span w h<=sort_span v h /\sort_work w h<=sort_work v h.
Proof. intro W;induction h as [|h [S0 T]];cbn [sort_span sort_work];[auto|].
  destruct(merge_monotone _ _ (S h) W);split;monotone. Qed.
Lemma propagate_monotone w v h :w<=v ->depth w h<=depth v h /\work w h<=work v h.
Proof. intro W;induction h as [|h [S0 T]];cbn [depth work];unfold unit_cost;split;monotone. Qed.
Lemma unit_monotone h w v :w<=v ->unit_span h w<=unit_span h v /\unit_work h w<=unit_work h v.
Proof.
  intro W;pose proof(sort_monotone _ _ h W) as [S0 T0];set(k:=w+h+1);set(j:=v+h+1);assert(K:k<=j) by (unfold k,j;lia).
  destruct(sort_monotone _ _ (S h) K) as [S1 T1];destruct(sort_monotone (S k) (S j) (S h) ltac:(lia)) as [S2 T2].
  destruct(propagate_monotone (2*k+5)(2*j+5)(S h) ltac:(lia)) as [P Q].
  unfold unit_span,unit_work,wire_size,wire_depth,NetCost.lane_cost,fetch_span,fetch_work,access_span,access_work,
    span_bound,work_bound,payload_bound,entry_bound,NetBatch.lane_cost,arithmetic_bound;fold k j;split;monotone.
Qed.
Lemma budget_widen h w u p x y :w<=u ->executes h w p x y ->executes h u p x y.
Proof. intros W [d [v [T [D V]]]];exists d,v;split;[exact T|].
  destruct(unit_monotone h w u W);split;eapply Nat.le_trans;[exact D|apply Nat.mul_le_mono_l;assumption|exact V|apply Nat.mul_le_mono_l;assumption]. Qed.

Lemma level_sort w h H :h<=H->sort_span w h<=sort_span w H /\sort_work w h<=sort_work w H.
Proof. induction 1;[auto|destruct IHle;cbn [sort_span sort_work];lia]. Qed.
Lemma level_propagate w h H :h<=H->depth w h<=depth w H /\work w h<=work w H.
Proof. induction 1;[auto|destruct IHle;cbn [depth work];lia]. Qed.
Lemma taller_budget h H w :h<=H ->unit_span h w<=unit_span H w /\unit_work h w<=unit_work H w.
Proof.
  intro L;set(k:=w+h+1);set(K:=w+H+1);assert (K0:k<=K) by (unfold k,K;lia).
  assert (SL:S h<=S H) by lia. assert (Wid:2^h<=2^H) by (apply Nat.pow_le_mono_r;lia).
  assert (W2:2^S h<=2^S H) by (apply Nat.pow_le_mono_r;lia).
  destruct(level_sort w h H L) as [S0 T0].
  destruct(level_sort k (S h)(S H) SL) as [Da Va],(sort_monotone k K (S H) K0) as [Db Vb].
  assert (S1:sort_span k (S h)<=sort_span K (S H)) by lia;assert(T1:sort_work k (S h)<=sort_work K (S H)) by lia.
  destruct(level_sort (S k) (S h)(S H) SL) as [Dc Vc],(sort_monotone(S k)(S K)(S H) ltac:(lia)) as [Dd Vd].
  assert(S2:sort_span(S k)(S h)<=sort_span(S K)(S H)) by lia;assert(T2:sort_work(S k)(S h)<=sort_work(S K)(S H)) by lia.
  destruct(level_propagate (2*k+5)(S h)(S H) SL) as [De Ve],(propagate_monotone(2*k+5)(2*K+5)(S H) ltac:(lia)) as [Df Vf].
  assert (P:depth(2*k+5)(S h)<=depth(2*K+5)(S H)) by lia;assert (Q:work(2*k+5)(S h)<=work(2*K+5)(S H)) by lia.
  unfold unit_span,unit_work,wire_size,wire_depth,NetCost.lane_cost,fetch_span,fetch_work,access_span,access_work,
    span_bound,work_bound,payload_bound,entry_bound,NetBatch.lane_cost,arithmetic_bound;fold k K;split;monotone.
Qed.
Lemma budget_taller h H w p x y :h<=H->executes h w p x y->executes H w p x y.
Proof. intros L [d [v [T [D V]]]];exists d,v;split;[exact T|].
  destruct(taller_budget _ _ w L);split;eapply Nat.le_trans;[exact D|apply Nat.mul_le_mono_l;assumption|exact V|apply Nat.mul_le_mono_l;assumption]. Qed.
