From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun GroupedRanges RangeMachine FrameDriver.
Import ListNotations.

(** The row count and lane capacity are input-length parameters. Row
    widths come from memory and may vanish. Prefix sums allocate only
    the nonempty rows. Each lane finds its row and its offset by reading
    that one common array of row ends. *)
Definition ticket n (cap:nat) sizes:=let stop:=fun j=>prefix sizes (S j) in
  fun i=>lower (S (scan_depth n)) stop (S i) 0 n.
Lemma owner_spec n cap (sizes:bank) i :i<cap->
 let j:=ticket n cap sizes i in
 j<=n /\(forall r,r<n-> (j=r <->prefix sizes r<=i<prefix sizes (S r))) /\
 (j=n <->prefix sizes n<=i).
Proof.
  intros I j;set (stop:=fun k=>prefix sizes (S k)).
  pose proof (locate (S (scan_depth n)) n stop (S i) ltac:(intros;unfold stop;apply prefix_mono;lia) 0 n
    ltac:(unfold cut;intuition lia) ltac:(rewrite Nat.pow_succ_r';pose proof (PRAMScan.covers n);pose proof (Nat.pow_nonzero 2 (scan_depth n) ltac:(lia));lia)) as [B [L R]].
  change (j<=j<=n) in B;change (forall i0,i0<j->stop i0<S i) in L;change (forall i0,j<=i0<n->S i<=stop i0) in R.
  split;[lia|];split.
  - intros r J;split.
    + intro E;subst r;split;[destruct j as [|j];[cbn;lia|specialize (L j ltac:(lia));unfold stop in L;lia]|
      specialize (R j ltac:(lia));unfold stop in R;lia].
    + intros [A C];destruct (Nat.lt_trichotomy j r) as [Low|[Eq|High]];auto.
      * destruct r;[lia|specialize (R r ltac:(lia));unfold stop in R;lia].
      * specialize (L r ltac:(lia));unfold stop in L;lia.
  - split.
    + intros E;destruct n as [|n];[cbn;lia|specialize (L n ltac:(lia));unfold stop in L;lia].
    + intros H;destruct (Nat.eq_dec j n);auto;specialize (R j ltac:(lia));unfold stop in R;
      pose proof (prefix_mono sizes (S j) n ltac:(lia));lia.
Qed.
Definition owner_code n:=Assign KeyReg (plusE Lane (Const 1)) (Assign LowReg (Const 0)
     (Assign HighReg (Const n) (search (S (scan_depth n))))).
Definition locate_cmd n cap:=Command cap 0 0 1 (owner_code n).
Definition local_cmd cap:=Command cap 1 0 2 (Publish Lane (minusE Lane (beforeE (ReadAt LeftBank Lane)))).
Definition program n cap:=scan_commands n 0 (scan_depth n)++[locate_cmd n cap;local_cmd cap].
Lemma owner_value n cap m i :execute (incoming m (locate_cmd n cap)) i initialized (owner_code n)=
 (i,lower (S (scan_depth n)) (m 0) (S i) 0 n).
Proof. unfold owner_code;cbn [execute plusE eval calculate];rewrite search_value;cbn [incoming setreg locate_cmd right_port banks];now rewrite Nat.add_1_r. Qed.
Theorem run_layout n cap m:let s:=m 0 in let cs:=program n cap in let final:=run cs m in
 Forall legal_stage (history cs m) /\effort cs<=(n+cap+1)*(90*(scan_depth n+2)) /\time cs<=90*(scan_depth n+2) /\
 (forall i,i<cap->final 1 i=ticket n cap s i /\ final 2 i=i-prefix s (ticket n cap s i)) /\
 (forall row k,row<n->k<s row->prefix s n<=cap->
   let p:=prefix s row+k in p<cap /\ final 1 p=row /\final 2 p=k).
Proof.
  intros s cs final;set (pre:=scan_commands n 0 (scan_depth n));set (a:=run pre m);set (c:=locate_cmd n cap);set (d:=local_cmd cap);set (b:=transition c a).
  destruct (scan_linked n 0 (scan_depth n) m) as [A [L [WC TC]]];fold pre a in A,L.
  assert (Val:forall p,p<n->a 0 p=prefix s (S p)) by (intros p P;rewrite A,scan_inclusive by exact P;reflexivity).
  assert (U:forall i,i<cap->execute (incoming a c) i initialized (lane_program c)=(i,ticket n cap s i)).
  { intros i I;unfold c;rewrite owner_value;unfold ticket;f_equal;apply lower_agrees with (n:=n);auto;lia. }
  destruct (command_lane c a ltac:(intros;rewrite U by assumption;reflexivity)) as [LC LD];fold b in LD.
  assert (Owners:forall i,i<cap->b 1 i=ticket n cap s i) by (intros i I;change (b (destination c) i=ticket n cap s i);rewrite (LD _ I),U by exact I;reflexivity).
  assert (Ends:forall p,p<n->b 0 p=prefix s (S p)) by (intros;unfold b;rewrite untouched by discriminate;now apply Val).
  assert (D:forall i,i<cap->execute (incoming b d) i initialized (lane_program d)=(i,i-prefix s (ticket n cap s i))).
  { intros i I;cbn [d local_cmd lane_program execute minusE eval calculate];rewrite (before_value (ReadAt LeftBank Lane) (b 1 i) (incoming b d) i initialized eq_refl).
    change ((i,i-before (b 0) (b 1 i))=(i,i-prefix s (ticket n cap s i)));rewrite Owners by auto.
    destruct (owner_spec n cap s i I) as [B _];destruct (ticket n cap s i);[reflexivity|cbn [before];now rewrite Ends by lia]. }
  destruct (command_lane d b ltac:(intros;rewrite D by assumption;reflexivity)) as [DL DV].
  assert (G:forall i,i<cap->final 1 i=ticket n cap s i /\final 2 i=i-prefix s (ticket n cap s i)).
  { intros i I;unfold final,cs,program;rewrite run_app;fold pre a;cbn [run];fold c d b;split.
    - rewrite untouched by discriminate;now apply Owners.
    - change (transition d b (destination d) i=i-prefix s (ticket n cap s i));rewrite DV,D by exact I;reflexivity. }
  split;[unfold cs,program;rewrite history_app;fold pre a;apply Forall_app;split;[exact L|cbn [history];fold c d b;constructor;[exact LC|constructor;[exact DL|constructor]]]|].
  pose proof (search_cost (S (scan_depth n))) as Search.
  pose proof (FrameDriver.scan_charge n 0 (scan_depth n)) as Charge;fold pre in Charge.
  unfold cs,program;fold pre c d;pose proof (append_charge pre [c;d]) as [X Y];rewrite X,Y.
  assert (B:budget (lane_program c)<=50*(scan_depth n+2)) by (unfold c,locate_cmd,owner_code;cbn [lane_program budget expression_bound plusE];lia).
  assert (A2:budget (lane_program d)<=15) by (unfold d,local_cmd;cbn [lane_program budget expression_bound minusE beforeE eqE];lia).
  change (width c) with cap in *;cbn [effort time];change (width c) with cap;change (width d) with cap.
  split;[nia|];split;[lia|];split;[exact G|].
  intros row k I K Room;set (p:=prefix s row+k);assert (Lim:p<prefix s (S row)) by (unfold p;cbn [prefix];lia).
  assert (P:p<cap) by (pose proof (prefix_mono s (S row) n ltac:(lia));lia).
  destruct (G _ P) as [O LT] .
  assert (H:ticket n cap s p=row) by (apply (proj2 (proj1 (proj2 (owner_spec n cap s p P)) row I));unfold p in *;lia).
  rewrite H in O,LT;unfold p in *;lia.
Qed.
