From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMParallelFrame RAMFrameLanes RecordCodec
  PRAMScan PRAMRows PRAMProgram PRAMState RadixMachine MachineRun BankLayout.
Import ListNotations.

(** Port zero holds the input words. Ports one through three receive the
    decoded opcode, exclusive end and payload. The remaining two ports
    accumulate framing failures and return the decision. *)
Definition accepts_payload t:=match t with rSort _|rVar _|rGlobal _|eSort _|eVar _|eGlobal _|eUse _|step _=>true|_=>false end.
Definition field j:=read_word LeftBank j 4.
Fixpoint recognize ts:=match ts with []=>Const 0|t::rest=>
  Select (eqE (Var KeyReg) (Const (opcode t)))
    (if accepts_payload t then Const (opcode t) else Select (Var LowReg) (Const 0) (Const (opcode t)))
    (recognize rest) end.
Definition decode:=Assign KeyReg (field 0) (Assign LowReg (field 1)
  (Publish Lane (Select (field 3) (Const 0) (recognize catalog)))).
Definition number_of ot:=match ot with Some t=>opcode t|None=>0 end.
Lemma recognize_value ts m i r : eval m i r (recognize ts) =
  match which ts (r KeyReg) with Some t=>number_of (load_arg t (r LowReg))|None=>0 end.
Proof.
  induction ts as [|t ts IH];[reflexivity|];cbn [recognize which find eqE eval calculate].
  rewrite (Nat.eqb_sym (r KeyReg) (opcode t));destruct (opcode t=?r KeyReg);[|exact IH];cbn [Nat.b2n Nat.eqb].
  destruct t;cbn [accepts_payload load_arg eval];try reflexivity;destruct (r LowReg=?0);reflexivity.
Qed.
Lemma field_eval m i r j : eval m i r (field j)=m LeftBank (4*i+j).
Proof. unfold field,read_word,plusE;cbn [eval calculate];f_equal;lia. Qed.
Lemma decode_value m i : execute m i initialized decode=(i,number_of (Framing.code (row (m LeftBank) i))).
Proof.
  unfold decode;cbn [execute];rewrite !field_eval;cbn [eval];rewrite field_eval,recognize_value;
    unfold row,unpack;cbn [Framing.code setreg];rewrite Nat.add_0_r;destruct (m LeftBank (4*i+3)=?0);[destruct (which catalog (m LeftBank (4*i)))|];reflexivity.
Qed.
Definition decode_tag n:=Command n 0 0 1 decode.
Definition decode_end n:=column n 0 2 2 4.
Definition decode_arg n:=Command n 1 0 3 (Publish Lane (Select (ReadAt LeftBank Lane) (read_word RightBank 1 4) (Const 0))).
Definition columns n:=[decode_tag n;decode_end n;decode_arg n].
Definition args xs i:=match nth_error xs i with Some (Cell (Some t) _)=>argument t|_=>0 end.
Lemma inside_row ws i : i<length ws/4 ->nth_error (records ws) i=Some (row (array ws) i).
Proof. intro I;unfold records;rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) I);reflexivity. Qed.
Lemma outside_row ws i : length ws/4<=i ->nth_error (records ws) i=None.
Proof. intro I;apply nth_error_None;unfold records;now rewrite length_map,length_seq. Qed.
Lemma raw_arg op k z t : unpack op k z=Some t ->argument t=k.
Proof. unfold unpack;destruct (z=?0), (which catalog op) as [v|];try discriminate;destruct v;cbn [load_arg];intros H;
  try (injection H as <-;reflexivity);destruct (Nat.eqb_spec k 0);try discriminate;injection H as <-;subst;reflexivity. Qed.
Lemma columns_run ws m : (forall i,m 0 i=array ws i) ->let n:=length ws/4 in let xs:=records ws in
  let next:=run (columns n) m in Forall legal_stage (history (columns n) m) /\
  (forall i,next 1 i=tags xs i) /\(forall i,next 2 i=ends xs i) /\(forall i,next 3 i=args xs i).
Proof.
  intros Input n xs;set (a:=decode_tag n);set (b:=decode_end n);set (c:=decode_arg n);
    set (m1:=transition a m);set (m2:=transition b m1).
  assert (W:forall i,execute (incoming m a) i initialized (lane_program a)=(i,number_of (Framing.code (row (array ws) i)))).
  { intros i;rewrite (execute_same _ (banks (array ws) (array ws))) by (intros [] j;apply Input);apply decode_value. }
  destruct (store_rows a m (tags xs)) as [L A].
  { intros i I;rewrite W;unfold tags,xs;rewrite inside_row by exact I;destruct (row (array ws) i) as [[t|] e];reflexivity. }
  { intros i I;unfold tags,xs;rewrite outside_row by exact I;reflexivity. }
  destruct (store_rows b m1 (ends xs)) as [J B].
  { intros i I;unfold ends,xs;rewrite inside_row by exact I;cbn [b decode_end column lane_program execute];unfold read_word,plusE;cbn [eval calculate];
    change ((i,m1 0 (2+i*4))=(i,array ws (4*i+2)));unfold m1;rewrite (untouched a m 0 ltac:(discriminate)),Input;f_equal;f_equal;lia. }
  { intros i I;unfold ends,xs;rewrite outside_row by exact I;reflexivity. }
  assert (Tag:forall i,m2 1 i=tags xs i) by (intro i;unfold m2;rewrite untouched by discriminate;apply A).
  destruct (store_rows c m2 (args xs)) as [K C].
  { intros i I;unfold args,xs;rewrite inside_row by exact I;cbn [c decode_arg lane_program execute eval];
    change ((i,if m2 1 i=?0 then 0 else m2 0 (1+i*4))=(i,match Framing.code (row (array ws) i) with Some t=>argument t|None=>0 end)).
    rewrite Tag;unfold tags,xs;rewrite inside_row by exact I;unfold m2,m1;rewrite !untouched by discriminate;rewrite Input;
      replace (1+i*4) with (4*i+1) by lia;unfold row;destruct (unpack _ _ _) as [t|] eqn:E;[|reflexivity].
    cbn [Framing.code];rewrite (raw_arg _ _ _ _ E);destruct t;reflexivity. }
  { intros i I;unfold args,xs;rewrite outside_row by exact I;reflexivity. }
  unfold columns;cbn [run history];fold a b c m1 m2;split;[repeat (apply Forall_cons;[assumption|]);apply Forall_nil|].
  split;[intro i;rewrite untouched by discriminate;apply Tag|];split;[intro i;rewrite untouched by discriminate;apply B|apply C].
Qed.

Definition frame n k:=Command n 1 2 4 (program_for n k).
Definition finish words n:=Command 1 4 4 5
  (if words mod 4=?0 then result_code n else Publish Lane (Const 0)).
Definition driver words k:=let n:=words/4 in columns n++frame n k::scan_commands n 4 (scan_depth n)++[finish words n].
Lemma scan_charge n port k:effort (scan_commands n port k)<=16*n*k /\time (scan_commands n port k)<=16*k.
Proof. induction k;[cbn;lia|]. cbn [scan_commands];pose proof (append_charge (scan_commands n port k) [add_round n port k]);
  cbn [effort time lane_program width add_round budget expression_bound scan_code ltE minusE plusE] in H;nia. Qed.
Definition per_record:=budget decode+body_budget+40.
Lemma driver_charge bytes k :let n:=bytes/4 in let q:=per_record+16*scan_depth n in
  effort (driver bytes k)<=(n+1)*q /\ time (driver bytes k)<=q.
Proof.
  intros n q;unfold driver;fold n;pose proof (append_charge (scan_commands n 4 (scan_depth n)) [finish bytes n]) as B.
  assert (Last:budget (lane_program (finish bytes n))<=7) by (unfold finish;destruct (_=?0),n;cbn [lane_program result_code budget expression_bound eqE];lia).
  cbn [effort time width finish] in B;pose proof (scan_charge n 4 (scan_depth n)).
  cbn [columns List.app effort time frame width decode_tag decode_end column decode_arg lane_program];rewrite constant_budget;
    unfold q,per_record;cbn [budget expression_bound read_word plusE];nia.
Qed.
Theorem frame_from_words ws m k : (forall i,m 0 i=array ws i) ->let cs:=driver (length ws) k in
  let n:=length ws/4 in let q:=per_record+16*scan_depth n in
  run cs m 5 0=Nat.b2n (aligned ws && framed k (records ws)) /\
  Forall legal_stage (history cs m) /\ work (history cs m)<=(n+1)*q /\ span (history cs m)<=q.
Proof.
  intro Input;intros cs n q;set (xs:=records ws);assert (N:length xs=n) by (unfold xs,records;now rewrite length_map,length_seq).
  pose proof (columns_run ws m Input) as [L [A [B C]]];fold n xs in A,B,C,L;set (m0:=run (columns n) m) in *.
  set (s:=frame n k);set (m1:=transition s m0).
  assert (E:forall i,execute (incoming m0 s) i initialized (lane_program s)=(i,indicator_zero (valid_at xs k) i)).
  { intros i;rewrite (execute_same _ (mem xs)) by (intros [] j;[apply A|apply B]).
    unfold indicator_zero;change (lane_program s) with (program_for n k);rewrite <-N;apply program_value. }
  destruct (command_lane s m0 ltac:(intros;rewrite E;reflexivity)) as [S F].
  set (sc:=scan_commands n 4 (scan_depth n));set (m2:=run sc m1).
  destruct (scan_linked n 4 (scan_depth n) m1) as [R [U [_ _]]];fold sc m2 in R,U.
  assert (D:forall i,i<n->m2 4 i=scan (indicator_zero (valid_at xs k)) (scan_depth n) i).
  { intros i I;rewrite R by auto;apply scan_same with (n:=n);auto;intros j J;unfold m1;
    change (transition s m0 (destination s) j=indicator_zero (valid_at xs k) j);rewrite (F j J),E;reflexivity. }
  set (last:=finish (length ws) n);destruct (command_lane last m2) as [V W].
  { unfold last,finish;destruct (_=?0),n;intros;reflexivity. }
  pose proof (driver_charge (length ws) k) as [H K];pose proof (charged cs m) as [P Q];fold cs n q in H,K.
  split.
  - unfold cs,driver;fold n s sc last;rewrite run_app;fold m0;cbn [run];fold m1;rewrite run_app;fold m2;cbn [run].
    change (transition last m2 (destination last) 0=Nat.b2n (aligned ws && framed k xs));rewrite (W 0 ltac:(change (0<1);lia)),<-frame_exact.
    unfold last,finish,aligned;destruct (length ws mod 4=?0);[|reflexivity];cbn [andb lane_program];unfold frame_bit;rewrite N;
    destruct n as [|j];[reflexivity|];cbn [result_code execute eval eqE calculate incoming banks left_port snd];
    now rewrite D by lia.
  - split;[unfold cs,driver;fold n s sc last;rewrite history_app;apply Forall_app;split;[exact L|];fold m0;cbn [history];fold m1;
      constructor;[exact S|];rewrite history_app;apply Forall_app;split;[exact U|now constructor]|lia].
Qed.
