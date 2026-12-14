From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PRAMScan PRAMNames PRAMProgram PRAMState PRAMClosed PRAMClassifyProgram
  MachineRun BankLayout RadixMachine RankCost PRAMNamePorts.
Import ListNotations.

Definition local_code top:=Assign KeyReg (ReadAt LeftBank Lane) (Assign LowReg (Half (Half (Var KeyReg)))
  (Publish Lane (Select (eqE (minusE (Var KeyReg) (Calc Times (Const 4) (Var LowReg))) (Const 2))
         (minusE (ReadAt RightBank Lane) (Var LowReg)) (Const top)))).
Definition initial n top:=Command n 0 5 6 (local_code top).
Definition extend n k:=concatenate (k*n) n 7 0 6 0 7.
Definition advance n top k:=Command n 6 6 6 (min_code n top (2^k)).
Fixpoint columns n top h:=match h with 0=>[initial n top;extend n 0]|S k=>columns n top k++[advance n top k;extend n (S k)] end.
Lemma quotient_word k tag:tag<4->(4*k+tag)/2/2=k.
Proof. intro T;rewrite Nat.Div0.div_div;change (2*2) with 4;replace (4*k+tag) with (tag+k*4) by lia;rewrite Nat.div_add,Nat.div_small by lia;lia. Qed.
Lemma local_value xs top m i: i<length xs->
 m 0 i=token_word (fst (nth i xs (rank_token 0,0)))->m 5 i=snd (nth i xs (rank_token 0,0))->
 execute (incoming m (initial (length xs) top)) i initialized (local_code top)=
 (i,binder_level top (nth i xs (rank_token 0,0))).
Proof.
  intros I T D;cbn [incoming left_port right_port initial local_code execute eval eqE minusE calculate setreg banks];rewrite T,D.
  destruct (nth i xs (rank_token 0,0)) as [[r|j|k|o] h];cbn [fst snd token_word binder_level].
  - pose proof (quotient_word r 0 ltac:(lia)) as Q;rewrite Nat.add_0_r in Q;rewrite Q;rewrite Nat.sub_diag;reflexivity.
  - rewrite quotient_word by lia;replace (4*j+1-4*j) with 1 by lia;reflexivity.
  - rewrite quotient_word by lia;replace (4*k+2-4*k) with 2 by lia;reflexivity.
  - destruct o;reflexivity.
Qed.
Lemma step_value n top k data m: n=length data->RadixMachine.agrees n (m 6) (PRAMClosed.minimum top data k)->
 let c:=advance n top k in legal_stage (as_stage c m) /\RadixMachine.agrees n (transition c m 6) (PRAMClosed.minimum top data (S k)).
Proof.
  intros -> R c;destruct (implements c m (minimum_stage top data k) (minimum_legal _ _ _) eq_refl) as [L A].
  { intros i I;cbn [advance c incoming left_port right_port lane_program write_at inputs minimum_stage local execute min_code minE eval calculate ltE plusE setreg banks].
    rewrite R by assumption;destruct (Nat.ltb_spec (i+2^k) (length data));cbn [Nat.b2n Nat.eqb];[now rewrite R by assumption|reflexivity]. }
  auto.
Qed.
Theorem scope_ports top xs h m:
 let n:=length xs in (forall i,i<n->m 0 i=token_word (fst (nth i xs (rank_token 0,0))) /\m 5 i=snd (nth i xs (rank_token 0,0)))->
 let data:=map (binder_level top) xs in let cs:=columns n top h in let st:=run cs m in
 Forall legal_stage (history cs m) /\RadixMachine.agrees n (st 6) (PRAMClosed.minimum top data h) /\
 forall j i,j<=h->i<n->st 7 (j*n+i)=scope_bank top data (j*n+i).
Proof.
  intros n Input data;assert (N:length data=n) by (unfold data;apply length_map).
  induction h as [|k IH];intros cs st.
  - set (c:=initial n top);set (s:=transition c m).
    destruct (command_lane c m ltac:(intros;reflexivity)) as [L E];fold s in E.
    assert (V:RadixMachine.agrees n (s 6) (PRAMClosed.minimum top data 0)).
    { intros i I;change (s (destination c) i=PRAMClosed.minimum top data 0 i);rewrite E by exact I;
      destruct (Input i I) as [T D];pose proof (local_value xs top m i I T D) as Q;
      change (execute (incoming m c) i initialized (lane_program c)=(i,binder_level top (nth i xs (rank_token 0,0)))) in Q;rewrite Q;
      change (binder_level top (nth i xs (rank_token 0,0))=nth i (map (binder_level top) xs) (binder_level top (rank_token 0,0)));now rewrite map_nth. }
    destruct (concatenate_effect 0 n 7 0 6 0 7 s) as [B [_ [C _]]].
    split;[constructor;[exact L|constructor;[exact B|constructor]]|].
    assert (Q:forall i,st 6 i=s 6 i) by (intros;unfold st,cs;cbn [columns run];apply untouched;discriminate).
    split;[intros i I;rewrite Q;apply V;exact I|].
    intros j i J I;replace j with 0 by lia;rewrite <-N,scope_read by lia;cbn [Nat.mul Nat.add];rewrite <-(V i I);apply C;exact I.
  - destruct IH as [L [D A]];set (s:=run (columns n top k) m);set (c:=advance n top k);set (p:=transition c s);fold s in A,D.
    destruct (step_value n top k data s (eq_sym N) D) as [LC O];fold c p in LC,O.
    set (e:=extend n (S k));destruct (concatenate_effect (S k*n) n 7 0 6 0 7 p) as [LE [Old [New _]]];fold e in LE,Old,New.
    unfold region in Old,New;cbn [Nat.add] in Old,New.
    unfold st,cs;cbn [columns];rewrite history_app,run_app;fold s c e;cbn [history run];fold p;split.
    + apply Forall_app;split;[exact L|constructor;[exact LC|constructor;[exact LE|constructor]]].
    + split;[intros i I;rewrite untouched by discriminate;now apply O|]. intros j i J I;destruct (Nat.eq_dec j (S k)) as [->|K].
      * rewrite New by exact I;rewrite <-N,scope_read by lia;now apply O.
      * rewrite Old by nia;unfold p;rewrite untouched by discriminate;apply A;lia.
Qed.
Theorem scope_cost n top h:let cs:=columns n top h in time cs<=150*(h+1) /\effort cs<=(h+1)*n*(150*(h+1)).
Proof.
  intro cs;assert (T:time cs<=150*(h+1)).
  { unfold cs;induction h;cbn [columns];[cbn [time initial extend lane_program local_code concatenate read_word plusE minusE eqE ltE budget expression_bound Nat.max Nat.add];lia|].
    rewrite (proj2 (append_charge _ _));cbn [time advance extend min_code minE lane_program concatenate read_word plusE minusE eqE ltE budget expression_bound Nat.max Nat.add];cbv zeta in IHh;lia. }
  split;[exact T|];eapply Nat.le_trans;[apply bounded_width|now apply Nat.mul_le_mono_l];unfold cs;
    assert (B:forall k,k<=h->Forall (fun c=>width c<=(h+1)*n) (columns n top k)).
  { induction k;intros I;cbn [columns];[repeat constructor;cbn;nia|apply Forall_app;split;[apply IHk;lia|repeat constructor;cbn;nia]]. }
  now apply B.
Qed.
