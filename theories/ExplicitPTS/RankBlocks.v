From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState RankSegments.
Import ListNotations.

(** Four consecutive memory words store opens, closes, the biased maximum
    and the failure bit. The append operation below is lane code. *)
Definition get (s:summary) j:=match j with 0=>opened s|1=>closed s|2=>peak s|3=>Nat.b2n (failed s)|_=>0 end.
Definition word (f:nat->summary) a:=get (f (a/4)) (a mod 4).
Lemma word_at f i j : j<4 -> word f (4*i+j)=get (f i) j.
Proof. intro J;unfold word;replace (4*i+j) with (j+i*4) by lia;rewrite Nat.div_add,Nat.Div0.mod_add by lia;
  rewrite Nat.div_small,Nat.mod_small by auto;reflexivity. Qed.
Definition choose4 fld (a b c d:expr):=Select (eqE fld (Const 0)) a (Select (eqE fld (Const 1)) b
  (Select (eqE fld (Const 2)) c d)).
Definition project (f:nat->nat) j:=match j with 0=>f 0|1=>f 1|2=>f 2|_=>f 3 end.
Lemma choose_value m i r fld a b c d : eval m i r (choose4 fld a b c d)=
  match eval m i r fld with 0=>eval m i r a|1=>eval m i r b|2=>eval m i r c|_=>eval m i r d end.
Proof. unfold choose4,eqE;cbn [eval calculate];destruct (eval m i r fld) as [|[|[|k]]];reflexivity. Qed.
Definition shiftE x d:=Select x (plusE x d) (Const 0).
Definition maxE x y:=Select (ltE x y) y x.
Definition combine_field fld (a b:nat->expr):=choose4 fld
  (plusE (a 0) (b 0)) (plusE (a 1) (b 1))
  (maxE (shiftE (a 2) (b 1)) (shiftE (b 2) (a 0)))
  (Select (a 3) (Const 1) (b 3)).
Lemma shift_eval m i r x d : eval m i r (shiftE x d)=shift (eval m i r x) (eval m i r d).
Proof. unfold shiftE,shift,plusE;cbn [eval calculate];now destruct (_=?0). Qed.
Lemma max_eval m i r x y : eval m i r (maxE x y)=Nat.max (eval m i r x) (eval m i r y).
Proof. unfold maxE,ltE;cbn [eval calculate];destruct (Nat.ltb_spec0 (eval m i r x) (eval m i r y));cbn [Nat.eqb Nat.b2n];lia. Qed.
Lemma combine_eval m i r fld a b v w j : eval m i r fld=j -> j<4 ->
  (forall z,z<4 ->eval m i r (a z)=get v z) ->(forall z,z<4 ->eval m i r (b z)=get w z) ->
  eval m i r (combine_field fld a b)=get (join v w) j.
Proof.
  intros F J A B;unfold combine_field;rewrite choose_value,F;destruct j as [|[|[|[|j]]]];try lia;
  rewrite ?max_eval,?shift_eval;cbn [eval plusE calculate];rewrite ?A,?B by lia;
  destruct v as [oa ca pa fa],w as [ob cb pb fb];cbn [get join RankSegments.failed peak opened closed];try reflexivity;destruct fa,fb;reflexivity.
Qed.
Definition quadruple a:=Calc Times (Const 4) a.
Definition quotient:=Half (Half Lane).
Definition remainder:=minusE Lane (quadruple quotient).
Lemma quotient_eval m i r : eval m i r quotient=i/4.
Proof. change (i/2/2=i/4);rewrite Nat.Div0.div_div by lia;reflexivity. Qed.
Lemma remainder_eval m i r : eval m i r remainder=i mod 4.
Proof. unfold remainder,minusE,quadruple;cbn [eval calculate];rewrite quotient_eval;
  pose proof (Nat.div_mod i 4 ltac:(lia));lia. Qed.
Definition item s stride j z:=ReadAt s (plusE (Calc Times (Const stride) j) (Const z)).
Definition optional_item s stride n j z:=Select (ltE j (Const n)) (item s stride j z) (Const 0).
Definition extend_code n d :=Assign LowReg quotient (Assign HighReg (plusE (Var LowReg) (Const d))
  (Publish Lane (combine_field remainder (item LeftBank 4 (Var LowReg)) (optional_item LeftBank 4 n (Var HighReg))))).
Definition agrees n (m:store) p f:=forall i,i<4*n ->m p i=word f i.
Definition outside n f:=forall i,n<=i->f i=empty.
Lemma block_out n f : outside n f ->forall k, outside n (block f k).
Proof. intros O k;induction k;intros i I;cbn [block];[auto|rewrite !IHk by lia;apply neutral_l]. Qed.
Lemma item_eval m n f : (forall i,i<4*n->m LeftBank i=word f i) ->
  forall s i r j z, s=LeftBank ->eval m i r j<n ->z<4 ->eval m i r (item s 4 j z)=get (f (eval m i r j)) z.
Proof. intros A s i r j z -> J Z;unfold item,plusE;cbn [eval calculate];rewrite A by lia;now apply word_at. Qed.
Lemma optional_eval m n f : (forall i,i<4*n->m LeftBank i=word f i) -> outside n f ->
  forall i r j z,z<4 -> eval m i r (optional_item LeftBank 4 n j z)=get (f (eval m i r j)) z.
Proof.
  intros A O i r j z Z;unfold optional_item,ltE;cbn [eval calculate].
  destruct (Nat.ltb_spec0 (eval m i r j) n);cbn [Nat.b2n Nat.eqb];[eapply item_eval;eauto|].
  rewrite (O (eval m i r j) ltac:(lia));destruct z as [|[|[|[|z]]]];reflexivity.
Qed.
Lemma extend_runs n k m f : outside n f ->(forall i,i<4*n->m LeftBank i=word (block f k) i) ->
  forall i,i<4*n->execute m i initialized (extend_code n (2^k))=(i,word (block f (S k)) i).
Proof.
  intros O A i I;unfold extend_code;cbn [execute];rewrite quotient_eval;cbn [eval plusE calculate setreg];
  set (r:=setreg HighReg _ _);unfold word;cbn [block];f_equal;eapply combine_eval;
    [apply remainder_eval|apply Nat.mod_upper_bound;lia| |].
  - intros z Z;apply (item_eval _ _ _ A);try reflexivity;auto;change (i/4<n);apply Nat.Div0.div_lt_upper_bound;lia.
  - intros z Z;apply (optional_eval _ _ _ A (block_out _ _ O k));exact Z.
Qed.
Definition level_command n p k:=Command (4*n) (p+k) (p+k) (p+S k) (extend_code n (2^k)).
Fixpoint levels n p k:=match k with 0=>[]|S j=>levels n p j++[level_command n p j] end.
Lemma extend_budget n d : budget (extend_code n d)<=400.
Proof. reflexivity || (cbv [extend_code budget expression_bound combine_field choose4 remainder quotient quadruple optional_item item shiftE maxE
  plusE ltE eqE minusE Nat.max Nat.add];lia). Qed.
Lemma prefix_retained cs m z : Forall (fun c=>destination c<>z) cs ->forall i,run cs m z i=m z i.
Proof. revert m;induction cs;intros m F i;cbn [run];auto;inversion F;subst;rewrite IHcs by auto;
  unfold transition;destruct (Nat.eqb_spec z (destination a));congruence. Qed.
Theorem build_levels n p k m f : outside n f -> agrees n m p f ->
  let stages:=levels n p k in
  (forall j,j<=k ->agrees n (run stages m) (p+j) (block f j)) /\
  Forall legal_stage (history stages m) /\ work (history stages m)<=1600*n*k /\ span (history stages m)<=400*k.
Proof.
  intros O B;induction k as [|k [IH [L [W T]]]];[cbn [levels history run work span fold_right];split;[intros j J;replace j with 0 by lia;now rewrite Nat.add_0_r|split;[constructor|split;lia]]|].
  cbn [levels];set (m0:=run (levels n p k) m);set (cmd:=level_command n p k).
  assert (X:forall i,i<4*n ->execute (incoming m0 cmd) i initialized (lane_program cmd)=(i,word (block f (S k)) i))
    by (apply extend_runs;[exact O|apply IH;lia]).
  destruct (command_lane cmd m0 ltac:(intros i I;rewrite (X _ I);reflexivity)) as [J V].
  rewrite run_app,history_app;fold m0;cbn [run history];rewrite Forall_app,work_app,span_app;split.
  - intros j H i I;destruct (Nat.eq_dec j (S k)) as [->|N].
    + change (transition cmd m0 (destination cmd) i=word (block f (S k)) i);rewrite (V _ I),(X _ I);reflexivity.
    + unfold transition;cbn [cmd level_command destination];rewrite (proj2 (Nat.eqb_neq (p+j) (p+S k)) ltac:(lia));apply IH;lia.
  - split;[split;auto|]. pose proof (stage_work_bound (as_stage cmd m0));pose proof (stage_span_bound (as_stage cmd m0)).
    pose proof (extend_budget n (2^k));cbn [as_stage cmd level_command local lane_program lanes width] in *.
    rewrite work_cons,span_cons;change (work [] ) with 0;change (span []) with 0;nia.
Qed.
