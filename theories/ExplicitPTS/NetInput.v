From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetPropagate NetCompare NetBatch NetGates NetCircuit NetCost NetAccess NetEnv NetMemory NetVector NetProgram NetStage NetBounds NetStore.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
From PTSrk.ExplicitPTS Require PRAMProgram VectorMachine PRAMState.
Import ListNotations.

Lemma raw_bank h t : regular h t->exists raw:bank tree h,encode (fun x=>x) raw=t.
Proof. induction 1 as [x|h l r L [a A] R [b B]];[exists(lane x);reflexivity|exists(fork a b);cbn;congruence]. Qed.
Lemma regular_words {A h} (f:A->tree) (t:bank A h) : words(encode f t)=map f(flatten t).
Proof. induction t;cbn [words encode flatten];[reflexivity|rewrite map_app;congruence]. Qed.
Lemma flat_size {A h} (t:bank A h) : length(flatten t)=2^h.
Proof. induction t;cbn [flatten];[reflexivity|rewrite length_app,IHt1,IHt2,Nat.pow_succ_r';lia]. Qed.
Lemma flat_index {A h} (t:bank A h) : forall i d,i<2^h ->nth i (flatten t)d=read t i.
Proof. induction t;intros i d I;[change (i<1) in I;replace i with 0 by lia;reflexivity|].
  cbn [flatten read];destruct (Nat.ltb_spec0 i (2^h)).
  - rewrite app_nth1 by (rewrite flat_size;lia);auto.
  - rewrite app_nth2 by (rewrite flat_size;lia);rewrite flat_size;apply IHt2;rewrite Nat.pow_succ_r' in I;lia.
Qed.
Fixpoint read_bits t :=match t with Bit b tl=>b::read_bits tl|_=>[] end.
Lemma read_stream xs :read_bits(stream xs)=xs.
Proof. induction xs;cbn;congruence. Qed.
Definition accept_words:=Op(MapOp BlankZero).
Theorem balanced_input h w ws t : regular h t -> words t=map stream ws++repeat Blank (2^h-length ws)->
  Forall(fun xs:list bool=>length xs<=w)ws->exists (out:bank(list bool)h),executes h w accept_words t (encode stream out) /\
    bounded_bits w out /\ forall i,i<2^h ->read out i=nth i ws [].
Proof.
  intros R E B;destruct(raw_bank _ _ R) as [raw <-];rewrite regular_words,map_id in E.
  assert (point:forall i,i<2^h -> read raw i=if i<?length ws then stream(nth i ws []) else Blank).
  { intros i I;rewrite <-(flat_index raw i Blank I),E;destruct(Nat.ltb_spec0 i (length ws)).
    - rewrite app_nth1 by (rewrite length_map;lia). rewrite (nth_indep (map stream ws) Blank (stream [])) by (rewrite length_map;lia);rewrite map_nth;reflexivity.
    - rewrite app_nth2 by (rewrite length_map;lia);rewrite nth_repeat;reflexivity. }
  destruct(credit_map h w BlankZero (fun x=>x) stream (fun x y=>y=read_bits x)raw) as [out [O Q]].
  { intros i I;rewrite point by auto;destruct(i<?length ws).
    - set(bs:=nth i ws []);exists bs,1,1;split;[destruct bs;eapply job;[reflexivity|constructor|reflexivity|constructor]|rewrite read_stream;unfold lane_cost;intuition lia].
    - exists [],1,1;split;[eapply job;[reflexivity|constructor]|cbn [read_bits];unfold lane_cost;intuition lia]. }
  exists out;split;[exact O|].
  assert (F:forall i,i<2^h->read out i=nth i ws []).
  { intros i I;rewrite Q,point by auto;destruct (Nat.ltb_spec0 i(length ws));[apply read_stream|rewrite nth_overflow by lia;reflexivity]. }
  split;[intros i I;rewrite F by auto;destruct(Nat.lt_ge_cases i(length ws));[apply (proj1 (Forall_nth _ _) B);assumption|rewrite nth_overflow by lia;cbn;lia]|exact F].
Qed.
Definition double_code:=Seq(fan(Op Identity)(Op(BroadcastWord [])))(Op CombineBanks).
Definition doubled {h} (t:bank(list bool)h):=fork t(bmap(fun _=>[])t).
Lemma double_bank h w (t:bank(list bool) h) : bounded_bits w t ->executes h w double_code(encode stream t)(encode stream(doubled t)).
Proof.
  intro B;eapply credit_seq;[eapply credit_fan;[apply compact_fits,physical_words,B|apply credit_id|apply credit_const;[cbn;lia|exact B]]|].
  eapply charge;[eapply op_external;[reflexivity|eapply job;[reflexivity|constructor]|reflexivity]|unfold unit_span;lia|unfold unit_work;lia].
Qed.
Fixpoint grow extra :=match extra with 0=>Op Identity|S e=>Seq(grow e)double_code end.
Fixpoint grown extra {h} (t:bank(list bool)h) :bank(list bool)(extra+h):=match extra with 0=>t|S e=>doubled(grown e t) end.
Lemma grown_lane extra h (t:bank(list bool)h) i :i<2^(extra+h)->read(grown extra t)i=if i<?2^h then read t i else [].
Proof. induction extra;cbn [grown Nat.add];intro I.
  - rewrite(proj2(Nat.ltb_lt _ _) I);reflexivity.
  - unfold doubled;destruct(Nat.lt_ge_cases i(2^(extra+h))) as [L|L];[rewrite read_l by auto;auto|].
    assert (2^h<=2^(extra+h)) by (apply Nat.pow_le_mono_r;lia).
    rewrite(proj2(Nat.ltb_ge i (2^h)) ltac:(lia));rewrite <-(Nat.sub_add _ _ L) at 1;rewrite read_r,bmap_read;reflexivity.
Qed.
Lemma grown_width extra h w (t:bank(list bool)h) :bounded_bits w t->bounded_bits w(grown extra t).
Proof. intros B i I;rewrite grown_lane by auto;destruct(Nat.ltb_spec0 i (2^h));[auto|cbn;lia]. Qed.
Lemma grow_bank extra h w (t:bank(list bool)h) : bounded_bits w t->
  executes (extra+h) w (grow extra)(encode stream t)(encode stream(grown extra t)).
Proof. intro W;induction extra;[apply credit_id|].
  eapply credit_seq;[eapply budget_taller;[|exact IHextra];lia|].
  eapply budget_taller with (h:=extra+h);[cbn [Nat.add];lia|apply double_bank,grown_width,W]. Qed.
Fixpoint first_lane h:=match h with 0=>Op ExposeBank|S j=>Seq(Op ExposeBank)(Seq(Op Left)(first_lane j)) end.
Lemma first_word h w (t:bank(list bool) h) : bounded_bits w t->executes h w (first_lane h)(encode stream t)(stream(read t 0)).
Proof.
  induction t as [x|h l L r R];intros B.
  - eapply charge;[eapply op_external;[reflexivity|eapply job;[reflexivity|constructor]|reflexivity]|unfold unit_span;lia|unfold unit_work;lia].
  - assert (0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia). rewrite read_l by lia.
    assert (Bl:bounded_bits w l) by (intros i I;specialize(B i ltac:(rewrite Nat.pow_succ_r';lia));now rewrite read_l in B by lia).
    assert (Br:bounded_bits w r) by (intros i I;specialize(B (i+2^h) ltac:(rewrite Nat.pow_succ_r';lia));now rewrite read_r in B).
    eapply credit_seq with (y:=Cell(encode stream l)(encode stream r)).
    + eapply charge;[eapply op_external;[reflexivity|eapply job;[reflexivity|constructor]|reflexivity]|unfold unit_span;lia|unfold unit_work;lia].
    + eapply budget_taller with(h:=h);[lia|eapply credit_seq;[apply credit_left;apply compact_fits,physical_words,Br|apply L,Bl]].
Qed.

Definition fresh {h} (input:bank(list bool)h) := File h (fun p=>if p=?0 then input else bmap(fun _=>[])input)(fun _=>[]).
Definition load_port p :=fan (if p=?0 then Op Identity else Op(BroadcastWord []))(Op(Literal [])).
Definition input_file ports :=pack_fields(map load_port(seq 0 ports)).
Definition input_store (ws:list(list bool)):PRAMState.store :=fun p i=>if p=?0 then number(nth i ws []) else 0.
Lemma fill_input h w ports (x:bank(list bool)h) : bounded_bits w x ->
  executes h w (input_file ports)(encode stream x)(packed ports(fresh x)) /\narrow ports w (fresh x).
Proof.
  intro B;assert (F:fits_wire h w(encode stream x)) by (apply compact_fits,physical_words,B).
  split.
  - apply pack_runs;[exact F|unfold file_fields]. generalize(seq 0 ports);intro ids;induction ids as [|p ids IH];cbn [map];constructor;[|exact IH].
    unfold load_port,bank_cell,fresh;cbn [rows fallback];destruct(p=?0);apply credit_fan;auto using credit_id,credit_literal.
    apply credit_const;[cbn;lia|exact B].
  - intros p I;cbn [fresh rows fallback];destruct(p=?0);split;auto;try(cbn;lia).
    intros i J;rewrite bmap_read;cbn;lia.
Qed.
Lemma loaded_values h ports ws (x:bank(list bool)h) :length ws<=2^h->(forall i,i<2^h ->read x i=nth i ws [])->
  describes ports (fresh x)(input_store ws).
Proof.
  intros W X p I i;cbn [fresh rows fallback];unfold input_store,VectorMachine.lookup,BatchMemory.fetch;
  destruct(p=?0),(Nat.ltb_spec0 i (2^h));rewrite ?bmap_read,?X by auto;try reflexivity;
  rewrite nth_overflow by lia;reflexivity.
Qed.
Lemma head_trace {A h} (f:A->tree)(t:bank A h):copyable(encode f t)->exists d v,
  trace(Job FirstBank (encode f t)[])d v [f(read t 0)] /\ d<=3*height(encode f t) /\v<=3*agents(encode f t).
Proof. induction t as [x|h l L r R];intro C.
  - exists 1,1;split;[eapply job;[reflexivity|constructor]|cbn [encode height agents];lia].
  - assert(0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia);rewrite read_l by lia;cbn [encode] in *;inversion C;subst.
    destruct(L ltac:(assumption)) as [dl [vl [Tl [Dl Vl]]]],(joined_erase(encode f r)ltac:(assumption)) as [dr [vr [Tr [Dr Vr]]]].
    destruct(join_trace DiscardLeft _ _ _ _ Tr _ _ _ _ _ Tl eq_refl) as [dj [J D]].
    eexists;eexists;split;[eapply job;[reflexivity|exact J]|cbn [height agents];lia]. Qed.
Lemma head_bank h w (t:bank(list bool)h):bounded_bits w t->executes h w (Op FirstInput)(encode stream t)(stream(read t 0)).
Proof. intro W;destruct(compact_fits _ _ _ (physical_words h w t W)) as [C [D V]];destruct(head_trace stream t C) as [d [v [T [Rd Rv]]]].
  eapply charge;[eapply op_external;[reflexivity|exact T|reflexivity]|unfold unit_span;lia|unfold unit_work;lia]. Qed.
Definition application ports (h:nat) extra w cs answer := Seq accept_words (Seq(grow extra)(Seq(input_file ports)
  (Seq(schedule ports w cs)(Seq(port_data answer)(Op FirstInput))))).
Theorem balanced_schedule ports h extra w cs answer ws t :let H:=extra+h in
  H<w->answer<ports->regular h t->words t=map stream ws++repeat Blank (2^h-length ws)->
  Forall(fun xs:list bool=>length xs<=w)ws->valid_schedule ports H w (input_store ws) cs ->
  exists bs,executes H (allocated ports H w)(application ports h extra w cs answer)t(stream bs) /\
    length bs<=w /\number bs=PRAMState.run cs (input_store ws) answer 0.
Proof.
  intros H Hlt A R Eq W V;assert (N:length ws<=2^h).
  { pose proof(regular_length _ _ R) as L;rewrite Eq,length_app,length_map,repeat_length in L;lia. }
  destruct(balanced_input _ _ _ _ R Eq W) as [x [X [B Px]]]. set(y:=grown extra x);assert(By:bounded_bits w y) by (apply grown_width,B).
  assert (Hg:h<=H) by (unfold H;lia);assert (Cap:2^h<=2^H) by (apply Nat.pow_le_mono_r;lia).
  assert (Y:describes ports(fresh y)(input_store ws)).
  { apply loaded_values;[change(length ws<=2^H);lia|intros i I;unfold y;rewrite grown_lane by auto;destruct(Nat.ltb_spec0 i (2^h));[auto|now rewrite nth_overflow by lia]]. }
  destruct(fill_input _ _ ports y By) as [Load Narrow];destruct(schedule_exact ports H w cs Hlt _ _ Narrow Y V) as [f [Schedule [Nf Rep]]].
  exists(read(rows f answer)0);split.
  - unfold application;eapply credit_seq;[eapply budget_widen;[apply allocated_wide|eapply budget_taller;[exact Hg|exact X]]|].
    eapply credit_seq;[eapply budget_widen;[apply allocated_wide|apply grow_bank;exact B]|].
    eapply credit_seq;[eapply budget_widen;[apply allocated_wide|exact Load]|].
    eapply credit_seq;[exact Schedule|eapply credit_seq;[eapply peek_data;eassumption|eapply budget_widen;[apply allocated_wide|apply head_bank;apply(Nf _ A)]]].
  - assert (Z:0<2^H) by (pose proof(Nat.pow_nonzero 2 H ltac:(lia));lia);split;[apply(Nf _ A);exact Z|].
    specialize(Rep _ A 0);unfold VectorMachine.lookup,BatchMemory.fetch in Rep;rewrite (proj2(Nat.ltb_lt _ _) Z),bmap_read in Rep;exact Rep.
Qed.
Corollary serial_words_to_schedule ports extra w cs answer ws :let h:=Nat.log2_up(length ws) in let H:=extra+h in
  H<w->answer<ports->Forall(fun xs:list bool=>length xs<=w)ws->valid_schedule ports H w (input_store ws) cs ->
  exists steps t bs,NetWords.runs steps (Meet Wrap(chain(map stream ws))[Nil])(Answer t) /\steps<=64*(length ws+1) /\
    executes H (allocated ports H w)(application ports h extra w cs answer)t(stream bs) /\length bs<=w /\
    number bs=PRAMState.run cs (input_store ws) answer 0.
Proof.
  intros h H B P W V;destruct(serial_word_bank(map stream ws)) as [d [t [T [R [E C]]]]];rewrite length_map in R,E,C.
  destruct(balanced_schedule ports h extra w cs answer ws t B P R E W V) as [a [Run Q]];exists d,t,a;auto.
Qed.
Corollary serial_bits_to_schedule c ports extra w cs answer ws :let h:=Nat.log2_up(length ws) in let H:=extra+h in
  0<c->H<w->answer<ports->NetBits.width c (length ws)<=w ->Forall(fun xs:list bool=>length xs=NetBits.width c (length ws)) ws ->
  valid_schedule ports H w (input_store ws) cs->
  exists steps t bs, NetBits.run c steps (boundary_state c 0 (concat ws) [])(Pack (Answer t)) /\steps<=(100+c)*(length(concat ws)+1) /\
    executes H (allocated ports H w)(application ports h extra w cs answer)t(stream bs) /\length bs<=w /\
    number bs=PRAMState.run cs (input_store ws) answer 0.
Proof. intros h H C B P W Shape V;destruct(serial_bit_bank c ws C Shape) as [d [t [T [R [E U]]]]].
  assert (Bw:Forall (fun xs:list bool=>length xs<=w)ws) by (eapply Forall_impl with(P:=fun xs:list bool=>length xs=NetBits.width c(length ws));[intros a L;cbn in L|- *;lia|exact Shape]).
  destruct(balanced_schedule ports h extra w cs answer ws t B P R E Bw V) as [a [Run Q]];exists d,t,a;auto. Qed.
