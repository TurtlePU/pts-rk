From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetALU NetControl NetPropagate NetBatch NetGates NetCircuit NetCost NetAccess NetEnv NetMemory.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
From PTSrk.ExplicitPTS Require PRAMProgram VectorMachine.
Import ListNotations.

Fixpoint digits w n := match w with 0=>[]|S k=>Nat.odd n::digits k (Nat.div2 n) end.
Lemma digits_length w : forall n,length(digits w n)=w.
Proof. induction w;cbn;auto. Qed.
Lemma digits_number w : forall n,n<2^w ->number(digits w n)=n.
Proof.
  induction w;intros n H;cbn [digits number Nat.pow] in *;[lia|].
  pose proof(Nat.div2_odd n);rewrite IHw by (destruct (Nat.odd n);cbn [Nat.b2n] in *;lia);lia.
Qed.
Definition numeral n:=digits (Nat.log2_up(S n)) n.
Lemma numeral_value n:number(numeral n)=n.
Proof. apply digits_number;assert(S n<=2^Nat.log2_up(S n)) by (apply Nat.log2_up_le_pow2;lia);lia. Qed.
Lemma numeral_bits n w:n<2^w->length(numeral n)<=w.
Proof. intro H;unfold numeral;rewrite digits_length;apply Nat.log2_up_le_pow2;lia. Qed.
Definition zip_code p q := Seq (fan p q)(Op PairLanes).
Definition pair_node {A B} (f:A->tree)(g:B->tree)(p:A*B):= Cell(f(fst p))(g(snd p)).
Lemma credit_zip_code {A B} h w (f:A->tree)(g:B->tree)(x:bank A h)(y:bank B h) input p q :
  fits_wire h w input -> executes h w p input (encode f x)->executes h w q input (encode g y)->
  executes h w (zip_code p q) input (encode(pair_node f g)(zip x y)).
Proof. intros;eapply credit_seq;[eapply credit_fan;eassumption|apply credit_zip]. Qed.
Definition choose_code c a b := Seq(zip_code c (zip_code a b))(Op(MapOp SelectValue)).
Definition choice {A} (p:list bool*(A*A)) := if number(fst p)=?0 then snd(snd p) else fst(snd p).
Lemma credit_choice {A} h w (f:A->tree) (c:bank (list bool) h)(a b:bank A h) input pc pa pb :
  fits_wire h w input -> executes h w pc input (encode stream c) ->
  executes h w pa input (encode f a) -> executes h w pb input (encode f b) ->
  bounded_bits w c ->(forall i,i<2^h ->physical (2*w+3) (f(read a i)) /\physical (2*w+3)(f(read b i))) ->
  exists (out:bank A h),executes h w (choose_code pc pa pb) input (encode f out) /\
  forall i,i<2^h -> read out i=if number(read c i)=?0 then read b i else read a i.
Proof.
  intros F C X Y B P. set (t:=zip c (zip a b)).
  destruct (credit_map h w SelectValue (pair_node stream(pair_node f f)) f (fun p y=>y=choice p) t) as [out [O Q]].
  { intros i I;unfold t;rewrite !zip_read;destruct(P i I) as [L R];specialize(B i I).
    destruct(choose_value (read c i) _ _ _ L R ltac:(lia)) as [d [v [T [D V]]]].
    exists (choice(read c i,(read a i,read b i))),d,v;split;[unfold choice;cbn [fst snd];destruct (_=?0);exact T|].
    unfold lane_cost;intuition lia. }
  exists out;split;[eapply credit_seq;[eapply credit_zip_code;[exact F|exact C|eapply credit_zip_code;eauto]|exact O]|].
  intros i I;specialize(Q i I);unfold t,choice in Q;now rewrite !zip_read in Q.
Qed.
Definition credit_half h w (x:bank (list bool) h) : bounded_bits w x ->
  exists (out:bank (list bool) h),executes h w (Op(MapOp Halve))(encode stream x)(encode stream out) /\
  bounded_bits w out /\ forall i,i<2^h ->number(read out i)=number(read x i)/2.
Proof.
  intros X;destruct(credit_map h w Halve stream stream (fun a b=>b=tl a) x) as [out [O R]].
  { intros i I;exists(tl(read x i)),1,1;split;[destruct(read x i);cbn [tl stream];eapply job;[reflexivity|apply result|reflexivity|apply result]|unfold lane_cost;intuition lia]. }
  exists out;split;[exact O|split;intros i I;rewrite R by auto;[specialize(X i I);destruct(read x i);cbn in *;lia|apply half_value]].
Qed.
Definition credit_calculate h w op (x y:bank (list bool) h) : bounded_bits w x ->bounded_bits w y ->
  (forall i,i<2^h ->PRAMProgram.calculate op (number(read x i))(number(read y i))<2^w) ->
  exists (out:bank (list bool) h),executes h w (Op(MapOp(Arithmetic op)))(encode(pair_node stream stream)(zip x y))(encode stream out) /\
  bounded_bits w out /\ forall i,i<2^h ->number(read out i)=PRAMProgram.calculate op (number(read x i))(number(read y i)).
Proof.
  intros X Y B;destruct(credit_map h w (Arithmetic op) (pair_node stream stream) stream
    (fun p a=>length a<=w /\ number a=PRAMProgram.calculate op (number(fst p))(number(snd p))) (zip x y)) as [out [O R]].
  { intros i I;rewrite zip_read. destruct(instruction_trace op _ _ _ (X i I)(Y i I)) as [bs [d [v [T [E [L [D V]]]]]]].
    exists(canonical bs),d,v;split;[exact T|];cbn [fst snd];specialize(L w (B i I));unfold lane_cost;lia. }
  exists out;split;[exact O|split;intros i I;specialize(R i I);rewrite zip_read in R;apply R].
Qed.
Lemma credit_fetch h w (m q:bank (list bool) h) def : bounded_bits w m->bounded_bits w q->length def<=w ->
  (forall i,i<2^h ->VectorMachine.lookup(bmap number m)(number def)(number(read q i))<2^w)->
  exists (out:bank (list bool) h),executes h w (Seq(Op Fetch)(Op(MapOp Normalize)))
    (Cell(encode stream m)(Cell(encode stream q)(stream def)))(encode stream out) /\ bounded_bits w out /\
  forall i,i<2^h ->number(read out i)=VectorMachine.lookup(bmap number m)(number def)(number(read q i)).
Proof.
  intros M Q D B;destruct(fetch_words w m q def M Q D) as [d [v [raw [T [E [L [Rd Rv]]]]]]].
  assert (F:executes h w (Op Fetch)(Cell(encode stream m)(Cell(encode stream q)(stream def)))(encode stream raw)).
  { eapply charge;[eapply op_external;[reflexivity|exact T|reflexivity]|unfold unit_span;lia|unfold unit_work;lia]. }
  destruct(credit_map h w Normalize stream stream (fun a b=> b=canonical a) raw) as [out [O R]].
  { intros i I;destruct(trim_trace(read raw i)) as [ds [vs [S0 [Ds Vs]]]];exists(canonical(read raw i)),ds,vs.
    specialize(L i I);split;[exact S0|unfold lane_cost;intuition lia]. }
  exists out;split;[eapply credit_seq;eassumption|split;intros i I;rewrite R by auto].
  - apply canonical_width;rewrite canonical_value,E by auto;auto.
  - rewrite canonical_value;auto.
Qed.

Fixpoint compile (w:nat) e := match e with
  | PRAMProgram.Const x=>Seq(project 4)(Op(BroadcastWord(numeral x)))
  | PRAMProgram.Lane=>project 4|PRAMProgram.Var r=>project(register_slot r)
  | PRAMProgram.Half a=>Seq(compile w a)(Op(MapOp Halve))
  | PRAMProgram.ReadAt src a=>Seq (fan (project(memory_slot src))(fan(compile w a)(project(2+memory_slot src))))
      (Seq(Op Fetch)(Op(MapOp Normalize)))
  | PRAMProgram.Calc op a b=>Seq(zip_code (compile w a)(compile w b))(Op(MapOp(Arithmetic op)))
  | PRAMProgram.Select c a b=>choose_code (compile w c)(compile w a)(compile w b) end.
Fixpoint expr_width w m i rho e := PRAMProgram.eval m i rho e<2^w /\ match e with
  | PRAMProgram.Const _|PRAMProgram.Lane|PRAMProgram.Var _=>True
  | PRAMProgram.Half a|PRAMProgram.ReadAt _ a=>expr_width w m i rho a
  | PRAMProgram.Calc _ a b=>expr_width w m i rho a /\expr_width w m i rho b
  | PRAMProgram.Select c a b=>expr_width w m i rho c /\expr_width w m i rho a /\expr_width w m i rho b end.
Lemma memory_proj h w (s:environment h) src : env_width w s ->
  executes h w (project(memory_slot src))(storage s)(encode stream(memory s src)).
Proof. intro W;pose proof(env_fits _ _ _ W) as F;destruct src;apply(select_field _ _ (slots s));[exact F|cbn;lia|exact F|cbn;lia]. Qed.
Lemma default_proj h w (s:environment h) src : env_width w s ->
  executes h w (project(2+memory_slot src))(storage s)(stream(default s src)).
Proof. intro W;pose proof(env_fits _ _ _ W) as F;destruct src;apply(select_field _ _ (slots s));[exact F|cbn;lia|exact F|cbn;lia]. Qed.
Lemma lane_proj h w (s:environment h) : env_width w s ->
  executes h w (project 4)(storage s)(encode stream(lane_ids s)).
Proof. intro W;apply(select_field _ _ (slots s));[now apply env_fits|cbn;lia]. Qed.
Lemma reg_proj h w (s:environment h) r : env_width w s ->
  executes h w (project(register_slot r))(storage s)(encode stream(registers s r)).
Proof. intro W;pose proof(env_fits _ _ _ W) as F;destruct r;apply(select_field _ _ (slots s));solve [exact F|cbn;lia]. Qed.
Definition expr_result h w (s:environment h) m rho e := exists out:bank (list bool) h,
  executes h w (compile w e)(storage s)(encode stream out) /\ bounded_bits w out /\
  forall i,i<2^h ->number(read out i)=PRAMProgram.eval m i (rho i) e.
Theorem expression h w (s:environment h) m rho : env_width w s ->represents s m rho ->forall e,
  (forall i,i<2^h ->expr_width w m i (rho i) e) ->expr_result h w s m rho e.
Proof.
  intros W R;destruct W as [M [D [L G]]], R as [Mem [Lane Reg]].
  assert (W:env_width w s) by (repeat split;auto). pose proof(env_fits _ _ _ W) as F.
  induction e as [n| |r|e IH|src e IH|op a A b B|c C a A b B];intros P;unfold expr_result;
  cbn [expr_width PRAMProgram.eval] in P;cbn [compile PRAMProgram.eval].
  - exists(bmap(fun _=>numeral n)(lane_ids s));split.
    + eapply credit_seq;[apply lane_proj;exact W|apply credit_const;[apply numeral_bits;apply(P 0);pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia|exact L]].
    + split;intros i I;rewrite bmap_read;[apply numeral_bits;apply(P i I)|apply numeral_value].
  - exists(lane_ids s);split;[apply lane_proj;exact W|auto].
  - exists(registers s r);split;[apply reg_proj;exact W|auto].
  - destruct(IH ltac:(intros i I;apply(P i I))) as [x [T [X E]]].
    destruct(credit_half _ _ x X) as [out [O [B Q]]];exists out;split;[eapply credit_seq;eassumption|].
    split;[exact B|intros i I;now rewrite Q,E by auto].
  - destruct(IH ltac:(intros i I;apply(P i I))) as [q [Q [Lq Eq]]].
    destruct(credit_fetch h w (memory s src) q (default s src) (M src) Lq (D src)) as [out [T [Bo E]]].
    { intros i I;rewrite Mem,Eq by auto;apply(P i I). }
    exists out;split;[eapply credit_seq;[eapply credit_fan;[exact F|apply memory_proj;auto|eapply credit_fan;[exact F|exact Q|apply default_proj;auto]]|exact T]|].
    split;[exact Bo|intros i I;rewrite E,Mem,Eq by auto;reflexivity].
  - destruct(A ltac:(intros i I;apply(P i I))) as [x [Px [Wx Ex]]];destruct(B ltac:(intros i I;apply(P i I))) as [y [Py [Wy Ey]]].
    destruct(credit_calculate h w op x y Wx Wy) as [out [O [Lout E]]].
    { intros i I;rewrite Ex,Ey by auto;apply(P i I). }
    exists out;split;[eapply credit_seq;[eapply credit_zip_code;eassumption|exact O]|].
    split;[exact Lout|intros i I;now rewrite E,Ex,Ey by auto].
  - destruct(C ltac:(intros i I;apply(P i I))) as [z [Pz [Wz Ez]]].
    destruct(A ltac:(intros i I;apply(P i I))) as [x [Px [Wx Ex]]];destruct(B ltac:(intros i I;apply(P i I))) as [y [Py [Wy Ey]]].
    destruct(credit_choice h w stream z x y _ _ _ _ F Pz Px Py Wz) as [out [O Q]].
    { intros i I;destruct(stream_size(read x i)) as [Cx Ax],(stream_size(read y i)) as [Cy Ay];specialize(Wx i I);specialize(Wy i I);unfold physical;intuition lia. }
    exists out;split;[exact O|split;intros i I;rewrite Q by auto].
    + destruct (_=?0);auto.
    + rewrite Ez by auto;destruct (_=?0);auto.
Qed.
