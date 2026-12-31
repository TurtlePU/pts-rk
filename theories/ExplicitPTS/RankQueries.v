From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState RankSegments RankBlocks.
Import ListNotations.

Record cursor:=Cursor { position:nat; remaining:nat; answer:summary }.
Definition field (s:cursor) j:=if j <? 4 then get (answer s) j else
  match j with 4=>position s|5=>remaining s|_=>0 end.
Definition state_word (f:nat->cursor) i:=field (f (i/8)) (i mod 8).
Lemma state_at f i j : j<8 ->state_word f (8*i+j)=field (f i) j.
Proof. intro J;unfold state_word;replace (8*i+j) with (j+i*8) by lia;rewrite Nat.div_add,Nat.Div0.mod_add by lia;
  rewrite Nat.div_small,Nat.mod_small by auto;reflexivity. Qed.
Definition advance f k s:=let d:=2^k in if d<=?remaining s then
  Cursor (position s+d) (remaining s-d) (join (answer s) (block f k (position s))) else s.
Definition done f k s:=join (answer s) (query f k (position s) (remaining s)).
Lemma advanced f k s : done f (S k) s=done f k (advance f k s).
Proof. unfold done,advance;cbn [query];destruct (2^k<=?remaining s);cbn [answer remaining position];auto using eq_sym,join_assoc. Qed.
Definition width8:=Half quotient.
Definition rem8:=minusE Lane (Calc Times (Const 8) width8).
Lemma width_value m i r : eval m i r width8=i/8.
Proof. change (i/2/2/2=i/8);rewrite !Nat.Div0.div_div;reflexivity. Qed.
Lemma rem_value m i r : eval m i r rem8=i mod 8.
Proof. unfold rem8,minusE;cbn [eval calculate];rewrite width_value;pose proof (Nat.div_mod i 8 ltac:(lia));lia. Qed.
Definition update d:=let fld:=Var KeyReg in let row:=Var LowReg in let p:=Var HighReg in let left:=Var MidReg in
  Assign LowReg width8 (Assign KeyReg rem8
  (Assign HighReg (item LeftBank 8 row 4) (Assign MidReg (item LeftBank 8 row 5)
    (Publish Lane (Select (ltE left (Const d)) (ReadAt LeftBank Lane)
      (Select (ltE fld (Const 4)) (combine_field fld (item LeftBank 8 row) (item RightBank 4 p))
       (Select (eqE fld (Const 4)) (plusE p (Const d))
         (Select (eqE fld (Const 5)) (minusE left (Const d)) (Const 0))))))))).
Definition current n (m:store) q states:=forall i,i<8*n ->m q i=state_word states i.
Definition valid n s:=position s+remaining s<=n.
Lemma update_value n f k states m :
  (forall j,j<n -> valid n (states j)) ->
  (forall i,i<8*n->m LeftBank i=state_word states i) ->
  (forall i,i<4*n->m RightBank i=word (block f k) i) ->
  forall i,i<8*n->execute m i initialized (update (2^k))=(i,state_word (fun j=>advance f k (states j)) i).
Proof.
  intros Valid L R i I;assert (J:i/8<n) by (apply Nat.Div0.div_lt_upper_bound;lia).
  set (j:=i/8) in *;set (z:=i mod 8);assert (Z:z<8) by (unfold z;apply Nat.mod_upper_bound;lia).
  unfold update;cbn [execute];rewrite width_value,rem_value;fold j z.
  cbn [item plusE eval calculate setreg];
  rewrite (L (8*j+4) ltac:(lia)),(L (8*j+5) ltac:(lia)),!state_at by lia.
  cbn [field Nat.ltb Nat.eqb];set (rho:=setreg MidReg _ _).
  cbn [eval ltE eqE minusE plusE calculate];unfold rho;cbn [setreg];fold j z.
  change (field (states j) 5) with (remaining (states j));change (field (states j) 4) with (position (states j));
  unfold state_word at 1;fold j z;unfold advance;destruct (Nat.ltb_spec0 (remaining (states j)) (2^k)) as [B|B];
  destruct (Nat.leb_spec0 (2^k) (remaining (states j)));try lia;cbn [Nat.b2n Nat.eqb];f_equal.
  - rewrite L by auto;reflexivity.
  - assert (P:position (states j)<n) by (specialize (Valid j J);unfold valid in Valid;pose proof (Nat.pow_nonzero 2 k);lia).
    set (rr:=setreg MidReg _ _).
    destruct (Nat.ltb_spec0 z 4) as [Z4|Z4];cbn [Nat.b2n Nat.eqb].
    + unfold field;rewrite (proj2 (Nat.ltb_lt _ _) Z4);cbn [answer];eapply combine_eval;[reflexivity|auto| |].
      * intros x X;change (m LeftBank (8*j+x)=get (answer (states j)) x);rewrite L,state_at by lia;
        unfold field;now rewrite (proj2 (Nat.ltb_lt _ _) X).
      * intros x X;change (m RightBank (4*position (states j)+x)=get (block f k (position (states j))) x);
        rewrite R by lia;now apply word_at.
    + unfold field;rewrite (proj2 (Nat.ltb_ge z 4) ltac:(lia));cbn [position remaining];
      destruct z as [|[|[|[|[|[|[|[|z]]]]]]]];try lia;reflexivity.
Qed.
Lemma advance_preserves n f k s : valid n s ->valid n (advance f k s).
Proof. unfold valid,advance;destruct (Nat.leb_spec0 (2^k) (remaining s));cbn [remaining position];lia. Qed.
Definition query_cmd n p q j:=Command (8*n) q (p+j) q (update (2^j)).
Fixpoint queries n p q k:=match k with 0=>[]|S j=>query_cmd n p q j::queries n p q j end.
Lemma update_budget d : budget (update d)<=500.
Proof. cbv [update width8 rem8 budget expression_bound item choose4 shiftE maxE combine_field
  quotient quadruple plusE minusE eqE ltE Nat.add Nat.max];lia. Qed.
Theorem run_queries n p q k f : p+k<q ->forall m states,
  (forall j,j<k->agrees n m (p+j) (block f j)) ->current n m q states ->
  (forall j,j<n->valid n (states j)) ->
  let cs:=queries n p q k in
  (forall j z,j<n ->z<4 ->run cs m q (8*j+z)=get (done f k (states j)) z) /\
  Forall legal_stage (history cs m) /\ work (history cs m)<=4000*n*k /\ span (history cs m)<=500*k.
Proof.
  induction k as [|k IH];intros P m state B Current V.
  - cbn [queries history run work span fold_right];split.
    + intros j z J Z;rewrite Current,state_at by lia;unfold done,field;rewrite (proj2 (Nat.ltb_lt _ _) Z);
      cbn [query];now rewrite neutral_r.
    + split;[constructor|split;lia].
  - set (cmd:=query_cmd n p q k);set (next:=fun j=>advance f k (state j)).
    assert (X:forall i,i<8*n ->execute (incoming m cmd) i initialized (lane_program cmd)=(i,state_word next i)).
    { apply update_value with (n:=n);[exact V|exact Current|apply B;lia]. }
    destruct (command_lane cmd m ltac:(intros i I;rewrite (X _ I);reflexivity)) as [J D].
    set (m':=transition cmd m).
    assert (N:current n m' q next) by (intros i I;change (transition cmd m (destination cmd) i=state_word next i);rewrite (D _ I),(X _ I);reflexivity).
    assert (Saved:forall j,j<k ->agrees n m' (p+j) (block f j)).
    { intros j K i I;unfold m',transition;cbn [cmd query_cmd destination];rewrite (proj2 (Nat.eqb_neq (p+j) q) ltac:(lia));apply B;lia. }
    destruct (IH ltac:(lia) m' next Saved N ltac:(intros j K;apply advance_preserves;auto)) as [Ans [L [W T]]].
    cbn [queries];fold cmd;cbn [run history];fold m';split.
    + intros;rewrite Ans by auto;rewrite advanced;reflexivity.
    + split;[constructor;auto|];rewrite work_cons,span_cons;pose proof (stage_work_bound (as_stage cmd m));
      pose proof (stage_span_bound (as_stage cmd m));pose proof (update_budget (2^k));
      cbn [as_stage cmd query_cmd local lane_program lanes width] in *;nia.
Qed.
