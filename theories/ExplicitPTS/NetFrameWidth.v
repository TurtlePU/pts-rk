From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetInput NetStore NetVector NetProgram NetPrecision.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes FrameDriver PRAMProgram PRAMState PRAMScan BankLayout.
Import ListNotations.

Lemma store_widen b u m :b<=u->store_bound b m->store_bound u m.
Proof. intros L M p i;specialize(M p i);assert(2^b<=2^u) by (apply Nat.pow_le_mono_r;lia);lia. Qed.
Lemma input_small ws b :Forall(fun x:list bool=>length x<=b)ws->store_bound b(input_store ws).
Proof. intros B p i;unfold input_store;destruct(p=?0);[|pose proof(Nat.pow_nonzero 2 b ltac:(lia));lia].
  eapply Nat.lt_le_trans;[apply word_range|apply Nat.pow_le_mono_r;[lia|]].
  destruct(Nat.lt_ge_cases i(length ws));[apply(proj1(Forall_nth _ _) B);assumption|rewrite nth_overflow by lia;cbn;lia]. Qed.
Lemma initialized_small b :regs_bound b initialized.
Proof. intros j;unfold initialized;pose proof(Nat.pow_nonzero 2 b ltac:(lia));lia. Qed.
Lemma history_good c cs m : Forall legal_stage (history (c::cs)m)->legal_stage(as_stage c m) /\Forall legal_stage(history cs(transition c m)).
Proof. cbn [history];inversion 1;auto. Qed.
Definition ports_ok n c:=(forall s,src c s<n) /\ PRAMState.destination c<n.
Lemma checked_command H w b m c : H<b->constants(lane_program c)<2^b ->store_bound b m ->
  ports_ok 6 c -> PRAMState.width c<=2^H ->legal_stage(as_stage c m)->expansion(lane_program c)*b<=w ->
  valid_command 6 H w m c /\store_bound(expansion(lane_program c)*b)(transition c m).
Proof. intros HB C M [J K] L Good Budget;pose proof(positive_expansion(lane_program c)) as P.
  assert (W:forall i,i<2^H ->program_width (expansion(lane_program c)*b) (incoming m c)i initialized(lane_program c)).
  { intros i I;apply program_bound;auto using initialized_small,memory_bound;[lia|assert(2^H<=2^b) by (apply Nat.pow_le_mono_r;lia);lia]. }
  split;[unfold valid_command;split;[exact J|split;[exact K|split;[exact L|split;[intros i I;eapply prog_weaken;[exact Budget|auto]|exact Good]]]]|].
  eapply transition_bound;[eapply store_widen;[|exact M];nia|intros i I;apply W;lia]. Qed.

Lemma header_limits n k a u : n<=u ->58<=u->literals a<=u ->literals(headerE n k a)<=u.
Proof. intros;destruct k;cbn [headerE andE kindE ltE eqE negE literals klass];lia. Qed.
Lemma field_limits n ks u :n<=u->58<=u ->constants(fields_code n ks)<=u.
Proof. intros N U;induction ks;cbn [fields_code constants test eqE reject literals];[lia|].
  pose proof(header_limits n a (Var KeyReg) u N U ltac:(cbn;lia));lia. Qed.
Lemma choose_limits n ts u :n<=u->58<=u ->constants(choose ts (fun t=>fields_code n(snd(layout t))))<=u.
Proof. intros N U;induction ts;cbn [choose reject constants literals eqE];[lia|].
  assert (opcode a<=58) by (destruct a;cbn;lia). pose proof(field_limits n (snd(layout a))u N U);lia. Qed.
Lemma frame_limits n k u :n<=u->58<=u->constants(program_for n k)<=u.
Proof. intros N U;pose proof(choose_limits n catalog u N U) as L;pose proof(header_limits n k (Const 0) u N U ltac:(cbn;lia));
  cbn [program_for root_code local_code eqE plusE andE reject constants literals];lia. Qed.
Lemma factor_frame n k :expansion(program_for n k)=expansion(program_for 0 raw).
Proof. destruct k;reflexivity. Qed.
Definition base_factor:=expansion decode+expansion(lane_program(decode_end 0))+expansion(lane_program(decode_arg 0))+expansion(program_for 0 raw)+5.
Lemma columns_limits n :Forall(fun c=>constants(lane_program c)<=58 /\expansion(lane_program c)<=base_factor /\PRAMState.width c=n /\ports_ok 6 c)(columns n).
Proof.
  assert (D:constants decode<=58) by (vm_compute;lia).
  assert (U:forall c,expansion c>0) by apply positive_expansion.
  unfold columns;repeat apply Forall_cons;try apply Forall_nil;
    unfold base_factor,decode_tag,decode_end,decode_arg,column,ports_ok,src;cbn [lane_program PRAMState.width PRAMState.destination];repeat split;
      try solve [intros [];cbn;lia|exact D|cbn [constants literals read_word plusE];lia|lia].
Qed.
Lemma frame_node n k :expansion(lane_program(frame n k))<=base_factor /\PRAMState.width(frame n k)=n /\ports_ok 6(frame n k).
Proof. unfold frame,base_factor,ports_ok,src;cbn [PRAMState.width lane_program PRAMState.destination];rewrite factor_frame;repeat split;try lia;intros [];cbn;lia. Qed.
Definition prepared n k:=columns n++[frame n k].
Lemma pre_limits n k :Forall(fun c=>constants(lane_program c)<=n+58 /\expansion(lane_program c)<=base_factor /\PRAMState.width c=n /\ports_ok 6 c)(prepared n k).
Proof.
  unfold prepared;apply Forall_app;split.
  - eapply Forall_impl;[|apply columns_limits];intros x [C [E [L P]]];cbn;intuition lia.
  - constructor;[split;[apply frame_limits;lia|apply frame_node]|constructor]. Qed.
Definition word_base h input:=h+input+10.
Definition pre_bits h input:=base_factor^4*word_base h input.
Definition frame_bits h input:=pre_bits h input+h+5.
Lemma word_base_size h input n:n<=2^h ->n+58<2^(word_base h input).
Proof. intro N;unfold word_base;rewrite !Nat.pow_add_r;change(2^10) with 1024;
  assert(0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia);assert(0<2^input) by (pose proof(Nat.pow_nonzero 2 input ltac:(lia));lia);nia. Qed.
Lemma pre_charge cs n h w b m :h<b->0<base_factor ->n<=2^h ->n+58<2^b ->store_bound b m->
  Forall(fun c=>constants(lane_program c)<=n+58 /\expansion(lane_program c)<=base_factor /\PRAMState.width c=n /\ports_ok 6 c)cs ->
  Forall legal_stage(history cs m)->base_factor^length cs*b<=w ->
  valid_schedule 6 h w m cs /\store_bound(base_factor^length cs*b)(PRAMState.run cs m).
Proof.
  revert b m;induction cs as [|c tl IH];intros b m HB F Cap Wide M Costs Good G.
  - cbn [length Nat.pow PRAMState.run valid_schedule];replace(1*b) with b by lia;auto.
  - inversion Costs as [|a l [C [E [L Ports]]] Rest];subst a l;destruct(history_good _ _ _ Good) as [Legal Tail].
    set(B:=base_factor*b);assert (b<=B) by (unfold B;nia);assert (2^b<=2^B) by (apply Nat.pow_le_mono_r;lia).
    assert (Pow:0<base_factor^length tl) by (pose proof(Nat.pow_nonzero base_factor (length tl)ltac:(lia));lia).
    assert (G':base_factor^(length tl)*B<=w) by (unfold B;cbn [length] in G;rewrite Nat.pow_succ_r' in G;nia).
    destruct(checked_command h w b m c HB ltac:(lia) M Ports ltac:(lia) Legal ltac:(unfold B in G';nia)) as [Vc Mc].
    destruct(IH B _ ltac:(lia) F Cap ltac:(lia) (store_widen (expansion(lane_program c)*b) B _ ltac:(unfold B;nia) Mc) Rest Tail G') as [V Mout].
    split;[now split|]. cbn [length PRAMState.run];replace(base_factor^S(length tl)*b) with (base_factor^length tl*B) by (unfold B;rewrite Nat.pow_succ_r';nia);exact Mout.
Qed.

Lemma valid_append n h w a b m :valid_schedule n h w m a ->valid_schedule n h w (PRAMState.run a m)b ->valid_schedule n h w m (a++b).
Proof. revert m;induction a;intros m V L;cbn [app];auto;destruct V as [C V];split;auto. Qed.
Lemma scan_precision h b q d m : h<b->d<2^b->store_bound b m ->forall i,i<2^h ->program_width(S b)(incoming m q)i initialized(scan_code d).
Proof.
  intros H D M i I;assert (i<2^b) by (eapply Nat.lt_le_trans;[exact I|apply Nat.pow_le_mono_r;lia]);pose proof(memory_bound b m q M) as B.
  cbn [scan_code program_width expr_width eval ltE minusE plusE calculate];rewrite Nat.pow_succ_r'.
  destruct (i<?d);cbn [Nat.b2n Nat.eqb];specialize(B LeftBank i) as L;specialize(B LeftBank (i-d)) as R;intuition lia.
Qed.
Lemma scan_file k n h w b m: h+2<=b->k<=h+1->n<=2^h->store_bound b m->b+k<=w->
  Forall legal_stage(history(scan_commands n 4 k)m)->valid_schedule 6 h w m (scan_commands n 4 k) /\store_bound(b+k)(PRAMState.run(scan_commands n 4 k)m).
Proof.
  revert m;induction k;intros m HB K N B G Hist;cbn [scan_commands] in *;[rewrite Nat.add_0_r;split;[exact I|exact B]|].
  change (Forall legal_stage (history(scan_commands n 4 k++[add_round n 4 k])m)) in Hist;rewrite PRAMState.history_app in Hist;apply Forall_app in Hist as [First Last];destruct(IHk m HB ltac:(lia) N B ltac:(lia) First) as [R Bound].
  set(s:=PRAMState.run(scan_commands n 4 k)m) in *;set(c:=add_round n 4 k) in *;inversion Last as [|u tl Legal Rest];subst.
  assert (Stride:2^k<2^(b+k)) by (apply Nat.pow_lt_mono_r;lia).
  assert (Width:forall i,i<2^h ->program_width(S(b+k))(incoming s c)i initialized(lane_program c)).
  { apply scan_precision;auto;lia. }
  assert (Ok:valid_command 6 h w s c).
  { unfold valid_command;split;[intros [];cbn [src c add_round left_port right_port];lia|].
    split;[cbn [c add_round PRAMState.destination];lia|split;[exact N|split;[intros i I;eapply prog_weaken;[|apply Width;exact I];lia|exact Legal]]]. }
  split;[apply valid_append;[exact R|];split;[exact Ok|exact I]|rewrite run_app;change (store_bound(b+S k)(transition c s))].
  replace (b+S k) with (S(b+k)) by lia;apply transition_bound;[apply(store_widen (b+k));auto|intros i I;apply Width;change(i<n) in I;lia].
Qed.
Lemma frame_schedule_width h inw ws kind :length ws<=2^h ->Forall(fun x:list bool=>length x<=inw)ws ->
  valid_schedule 6 h (frame_bits h inw) (input_store ws) (driver (length ws) kind).
Proof.
  intros Size WS;set(m:=input_store ws);set(n:=length ws/4).
  assert (numeric:forall i,m 0 i=array(map number ws)i).
  { intros i;unfold m,input_store,array;change (number(nth i ws [])=nth i (map number ws) (number []));now rewrite map_nth. }
  pose proof(frame_from_words (map number ws)m kind numeric) as [_ [Hist _]];rewrite length_map in Hist.
  set(pre:=prepared n kind);set(rounds:=scan_depth n);set(scan:=scan_commands n 4 rounds);set(last:=finish(length ws)n).
  assert (Eq:driver(length ws)kind=pre++scan++[last]) by (unfold driver,pre,prepared,columns,n,scan,rounds,last;reflexivity).
  rewrite Eq in *;rewrite history_app in Hist;apply Forall_app in Hist as [Start Hist];rewrite history_app in Hist;apply Forall_app in Hist as [Mid End].
  assert (N:n<=2^h) by (unfold n;assert(length ws/4<=length ws) by (apply Nat.Div0.div_le_upper_bound;lia);lia).
  assert (F:0<base_factor) by (unfold base_factor;lia).
  set(b:=word_base h inw);set(p:=pre_bits h inw);set(w:=frame_bits h inw).
  assert (Pos:0<base_factor^4) by (apply Nat.neq_0_lt_0,Nat.pow_nonzero;lia).
  assert (PB:b<=p) by (unfold p,pre_bits;fold b;nia).
  assert (R:rounds<=h+1).
  { unfold rounds,scan_depth;destruct n as [|n'];[cbn;lia|].
    assert (2^Nat.log2 (S n')<= S n') by (apply Nat.log2_spec;lia).
    destruct(Nat.lt_ge_cases h (Nat.log2(S n')));[assert(2^h<2^Nat.log2(S n')) by (apply Nat.pow_lt_mono_r;lia);lia|lia]. }
  assert (Wp:p+rounds+2<=w) by (unfold w,frame_bits;fold p;lia).
  assert (B:store_bound b m) by (eapply store_widen with(b:=inw);[unfold b,word_base;lia|apply input_small,WS]).
  assert (L:length pre=4) by reflexivity.
  destruct(pre_charge pre n h w b m ltac:(unfold b,word_base;lia) F N (word_base_size h inw n N) B (pre_limits n kind) Start
    ltac:(rewrite L;change(p<=w);lia)) as [V M]. rewrite L in M;change (store_bound p (PRAMState.run pre m)) in M.
  assert (H:h+2<=p) by (unfold b,word_base in PB;lia).
  destruct(scan_file rounds n h w p (PRAMState.run pre m) H R N M ltac:(lia) Mid) as [Schedule Ms].
  apply valid_append;[exact V|apply valid_append;[exact Schedule|]]. split;[|exact I].
  inversion End as [|s xs Good Rest];subst;unfold valid_command;split;[intros [];cbn [src last finish left_port right_port];lia|].
  split;[cbn [last finish PRAMState.destination];lia|split;[change(1<=2^h);pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia|split;[|exact Good]]].
  assert (Lt:2^(p+rounds)<2^w) by (apply Nat.pow_lt_mono_r;lia).
  assert (Cap:2^h<=2^(p+rounds)) by (apply Nat.pow_le_mono_r;lia).
  intros i I;unfold last,finish;cbn [lane_program];destruct (length ws mod 4=?0);destruct n as [|n'];cbn [result_code program_width expr_width eval calculate eqE];try (intuition lia).
  set(st:=PRAMState.run scan (PRAMState.run pre m)) in *;specialize(Ms 4 n');change (st 4 n'<2^(p+rounds)) in Ms;
    cbn [incoming left_port banks];destruct(st 4 n'=?0);cbn [Nat.b2n];intuition lia.
Qed.
