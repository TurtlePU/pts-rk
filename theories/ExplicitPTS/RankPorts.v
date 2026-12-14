From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import SortingNetwork GroupedRanges RankSegments RankBlocks RankQueries
  PRAMScan PRAMProgram PRAMState MachineRun RangeMachine.
Import ListNotations.

(** Adjacent lanes query the two endpoints of one product component.
    Clamping gives an empty or bounded interval on padding and malformed
    input, so unused lanes issue ordinary bounded reads as well. *)
Definition upper n p e:=Nat.max (S p) (Nat.min n e).
Definition key_at n grp stop i:=let p:=i/2 in grp p*n+
  if Nat.testbit i 0 then upper n p (stop p) else S p.
Definition endpoints n groups ends dst:=let row:=Var LowReg in let first:=plusE row (Const 1) in
  let e:=Var HighReg in Command (2*n) groups ends dst
  (Assign LowReg (Half Lane) (Assign HighReg (ReadAt RightBank row)
    (Publish Lane (plusE (Calc Times (ReadAt LeftBank row) (Const n))
      (Select (Calc Bit Lane (Const 0)) (maxE first (Select (ltE e (Const n)) e (Const n))) first))))).
Lemma endpoints_run n g e q m :
  let c:=endpoints n g e q in legal_stage (as_stage c m) /\forall i,i<2*n ->
   transition c m q i=key_at n (m g) (m e) i.
Proof.
  intro c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L A];split;auto;intros i I.
  change (transition c m (destination c) i=key_at n (m g) (m e) i);rewrite (A i I);unfold c,endpoints,key_at,upper;
    cbn [lane_program incoming left_port right_port execute snd];rewrite max_eval || idtac.
  cbn [eval calculate plusE ltE setreg banks];destruct (Nat.testbit i 0);cbn [Nat.b2n Nat.eqb];f_equal;try lia.
  rewrite max_eval;cbn [plusE ltE eval setreg calculate incoming right_port left_port banks].
  change (Nat.max (i/2+1) (if Nat.b2n (m e (i/2) <? n)=?0 then n else m e (i/2))=Nat.max (S (i/2)) (Nat.min n (m e (i/2)))).
  destruct (Nat.ltb_spec0 (m e (i/2)) n);cbn [Nat.b2n Nat.eqb];lia.
Qed.
Fixpoint shift k e:=match k with 0=>e|S j=>Half (shift j e) end.
Lemma shift_eval k e m i r : eval m i r (shift k e)=eval m i r e/2^k.
Proof. induction k;cbn [shift Nat.pow eval];[now rewrite Nat.div_1_r|rewrite IHk,Nat.Div0.div_div;
  f_equal;lia]. Qed.
Definition by_origin h source sorted dst:=let n:=2^h in let key:=Var LowReg in let origin:=Var HighReg in
  Command (4*n) source sorted dst (Assign LowReg (ReadAt RightBank quotient)
    (Assign HighReg (minusE key (Calc Times (shift h key) (Const n)))
    (Publish Lane (ReadAt LeftBank (plusE (quadruple origin) remainder))))).
Definition sorted_slots h grp (slot:nat->summary) j:=if j <? 2^h then slot (SortingNetwork.read (order h grp) j) else RankSegments.empty.
Lemma by_origin_run h g src sorted dst m slots : let n:=2^h in
  (forall j,j<n ->m sorted j=keys h g j) ->(forall i,i<4*n->m src i=word slots i) ->
  let c:=by_origin h src sorted dst in legal_stage (as_stage c m) /\ RankBlocks.agrees n (transition c m) dst (sorted_slots h g slots).
Proof.
  intros n Keys Data c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L A];split;auto;intros i I.
  change (transition c m (destination c) i=word (sorted_slots h g slots) i);rewrite (A i I).
  set (j:=i/4);set (z:=i mod 4);assert (J:j<n) by (unfold j;apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Z:z<4) by (apply Nat.mod_upper_bound;lia).
  unfold c,by_origin;cbn [lane_program incoming left_port right_port execute snd eval banks minusE calculate];
    rewrite quotient_eval,shift_eval;cbn [plusE quadruple eval calculate setreg incoming left_port right_port banks];rewrite remainder_eval;fold j z n;rewrite Keys by auto.
  set (p:=SortingNetwork.read (order h g) j);pose proof (origin_range h g j J) as P;fold p n in P.
  assert (O:keys h g j-keys h g j/n*n=p).
  { unfold keys,key;fold p n;rewrite (Nat.add_comm (g p*n) p),Nat.div_add by lia;rewrite Nat.div_small by lia;cbn [Nat.add];lia. }
  rewrite O;cbn [quadruple plusE eval calculate banks setreg];rewrite Data,word_at by lia.
  unfold word,sorted_slots;fold j z n;rewrite (proj2 (Nat.ltb_lt _ _) J);reflexivity.
Qed.

Definition range_start h g j:=bound h g (g j*2^h+S j).
Definition range_end h g stop j:=bound h g (g j*2^h+upper (2^h) j (stop j)).
Definition start_state h g stop main j:=let l:=range_start h g j in
  Cursor l (range_end h g stop j-l) (main j).
Lemma ordered_bounds h g u v : u<=v->bound h g u<=bound h g v.
Proof. intros M;pose proof(bound_spec h g u) as [U [A B]];pose proof(bound_spec h g v) as [V [C D]].
  destruct (Nat.le_gt_cases (bound h g u) (bound h g v));auto;specialize (A _ H);specialize (D (bound h g v) ltac:(lia));lia. Qed.
Lemma start_valid h g stop main j :valid (2^h) (start_state h g stop main j).
Proof. unfold valid,start_state,range_start,range_end;cbn [position remaining];pose proof(bound_spec h g (g j*2^h+upper (2^h) j (stop j))) as [B _].
  assert (W:bound h g (g j*2^h+S j)<=bound h g (g j*2^h+upper (2^h) j (stop j))) by (apply ordered_bounds;unfold upper;lia);lia.
Qed.
Lemma left_key n g stop j :key_at n g stop (2*j)=g j*n+S j.
Proof. unfold key_at;rewrite Nat.testbit_even_0,(Nat.mul_comm 2 j),Nat.div_mul by lia;reflexivity. Qed.
Lemma right_key n g stop j :key_at n g stop (2*j+1)=g j*n+upper n j (stop j).
Proof. unfold key_at;rewrite Nat.testbit_odd_0;replace (2*j+1) with (1+j*2) by lia;rewrite Nat.div_add by lia;reflexivity. Qed.
Definition init n main cuts out:=let k:=Var KeyReg in let j:=Var LowReg in let l:=item RightBank 2 j 0 in let r:=item RightBank 2 j 1 in
  Command (8*n) main cuts out (Assign LowReg width8 (Assign KeyReg rem8
    (Publish Lane (Select (ltE k (Const 4)) (ReadAt LeftBank (plusE (quadruple j) k))
      (Select (eqE k (Const 4)) l (Select (eqE k (Const 5)) (minusE r l) (Const 0))))))).
Lemma init_runs h grp stop a cuts out m main:
  let n:=2^h in (forall i,i<4*n->m a i=word main i) ->
  (forall i,i<2*n->m cuts i=bound h grp (key_at n grp stop i)) ->
  let c:=init n a cuts out in legal_stage (as_stage c m) /\current n (transition c m) out (start_state h grp stop main).
Proof.
  intros n M K c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L A];split;auto;intros i I.
  change (transition c m (destination c) i=state_word (start_state h grp stop main) i);rewrite (A i I).
  set (j:=i/8);set (z:=i mod 8);assert (J:j<n) by (unfold j;apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Z:z<8) by (apply Nat.mod_upper_bound;lia).
  unfold c,init;cbn [lane_program execute snd];rewrite width_value,rem_value;unfold state_word;fold j z.
  cbn [ltE eqE eval setreg calculate incoming left_port right_port banks];unfold field;destruct (Nat.ltb_spec0 z 4);cbn [Nat.eqb Nat.b2n].
  - cbn [quadruple plusE eval setreg calculate incoming left_port right_port banks];rewrite M,word_at by lia;reflexivity.
  - cbn [item minusE plusE eval setreg calculate incoming left_port right_port banks];rewrite Nat.add_0_r.
    destruct z as [|[|[|[|[|[|[|[|z]]]]]]]];try lia;cbn [Nat.eqb Nat.b2n];auto;
      rewrite !K by lia;rewrite ?left_key,?right_key;reflexivity.
Qed.
Definition rank_word s:=match finish s with None=>0|Some r=>S r end.
Definition answer_cmd n data out:=let read:=item LeftBank 8 Lane in Command n data data out
  (Publish Lane (Select (read 3) (Const 0) (plusE (minusE (read 2) (plusE (read 1) (Const 1))) (Const 1)))).
Lemma answer_runs n data out m ans:(forall j z,j<n ->z<4 ->m data (8*j+z)=get (ans j) z) ->
  let c:=answer_cmd n data out in legal_stage (as_stage c m) /\forall j,j<n ->transition c m out j=rank_word (ans j).
Proof.
  intros V c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L A];split;auto;intros i I.
  change (transition c m (destination c) i=rank_word (ans i));rewrite (A i I);unfold c,answer_cmd,rank_word,finish.
  cbn [lane_program execute eval item minusE plusE calculate incoming left_port banks snd];rewrite !V by lia.
  destruct (ans i) as [o v p []];cbn [get Nat.eqb Nat.b2n peak closed failed];auto;f_equal;lia.
Qed.
