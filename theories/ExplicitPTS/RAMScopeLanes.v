From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMScopeFields
  CompactScope CompactMachine CompactRecords PRAMScan PRAMRadix PRAMProgram PRAMRows.
Import ListNotations.

Definition entry_bit xs i := Nat.b2n (tags xs i =? opcode entry).
Definition count xs := prefix (entry_bit xs) (length xs).
Fixpoint tally ts := match ts with []=>0 | Some entry::xs=>S (tally xs) | _::xs=>tally xs end.
Lemma tally_words xs : count xs=tally (map Framing.code xs).
Proof.
  induction xs as [|[ot e] xs IH];[reflexivity|];unfold count;cbn [length];rewrite prefix_shift.
  change (Nat.b2n (opc ot =? opcode entry)+count xs=tally (ot::map Framing.code xs)).
  rewrite IH;destruct ot as [t|];try destruct t;reflexivity.
Qed.
Lemma raw_tally t : forall rest, tally (spell (raw_node t) rest)=tally rest.
Proof. induction t;try destruct o;intros;cbn [raw_node spell tally];rewrite ?IHt1,?IHt2;reflexivity. Qed.
Lemma arrows_tally xs : forall rest,tally (spell (arrows_node xs) rest)=tally rest.
Proof. induction xs as [|[k t] ts IH];intros;cbn [arrows_node spell tally];rewrite ?raw_tally,?IH;reflexivity. Qed.
Lemma path_tally p rest:tally (spell (trail_node p) rest)=tally rest.
Proof. destruct p;cbn [trail_node spell tally];rewrite raw_tally,arrows_tally;reflexivity. Qed.
Lemma proof_tally c : forall rest,tally (spell (proof_node c) rest)=tally rest.
Proof. induction c;intros;try destruct name;cbn [proof_node spell tally];repeat first [rewrite IHc|rewrite IHc1|rewrite IHc2|rewrite raw_tally|rewrite path_tally];reflexivity. Qed.
Lemma file_tally f : forall rest,tally (spell (library_node f) rest)=entries f+tally rest.
Proof. induction f;intros;cbn [library_node spell tally entries];[lia|];rewrite IHf,proof_tally,raw_tally;lia. Qed.
Lemma file_count xs f : CompactRecords.represents xs f -> count xs=entries f.
Proof. intros [_ E];rewrite tally_words,E,file_tally;cbn;lia. Qed.
Definition count_stage xs := Stage (length xs) (banks (tags xs) empty)
  (Publish Lane (eqE (ReadAt LeftBank Lane) (Const (opcode entry)))) (entry_bit xs).
Lemma count_legal xs : legal_stage (count_stage xs).
Proof. split;intros;[split;[assumption|reflexivity]|assumption]. Qed.
Definition payload t:=match t with rVar k|rGlobal k|eVar k|eGlobal k|eUse k=>k | _=>0 end.
Definition payloads xs i:=match nth_error xs i with Some (Cell (Some t) _)=>payload t | _=>0 end.
Definition counts xs:=scan (entry_bit xs) (scan_depth (length xs)).
Definition scope_inputs xs:=let n:=length xs in banks (packed n (tags xs) (payloads xs))
  (packed n (levels binding xs) (packed n (levels previous_entry xs) (counts xs))).
Definition scope_program n:=
  let tag:=ReadAt LeftBank Lane in let k:=ReadAt LeftBank (plusE (Const n) Lane) in
  let h:=ReadAt RightBank Lane in let d:=ReadAt RightBank (plusE (Const n) Lane) in
  let cap:=ReadAt RightBank (Const (n+(n+(n-1)))) in
  let select_tag t:=eqE tag (Const (opcode t)) in
  let case_of := fun (t:Framing.tag) x=> Select (select_tag t) (Const 1) x in
  let local_ := case_of (rVar 0) (select_tag (eVar 0)) in
  let global_ := case_of (rGlobal 0) (case_of (eGlobal 0) (select_tag (eUse 0))) in
  let available:=minusE cap (plusE (Const 1) d) in
  Publish Lane (Select local_ (negE (ltE k h)) (Select global_ (negE (ltE k available)) (eqE tag (Const 0)))).
Definition scope_stage xs := Stage (length xs) (scope_inputs xs) (scope_program (length xs)) (indicator_zero (live xs (count xs))).
Lemma scope_legal xs : legal_stage (scope_stage xs).
Proof.
  split;intros;[split;[assumption|]|assumption];change (i<length xs) in H.
  cbn [scope_stage write_at inputs local output scope_program execute eval scope_inputs banks plusE minusE ltE eqE negE calculate fst snd].
  rewrite !packed_right, !packed_left by lia.
  unfold counts;rewrite scan_inclusive by lia.
  replace (S (length xs-1)) with (length xs) by lia;fold (count xs).
  unfold indicator_zero,live,tags,payloads,current_h,current_g;destruct (nth_error xs i) as [[[t|] stop]|];
    try destruct t;cbn [payload opcode Nat.eqb local_check Nat.b2n];
    repeat match goal with |- context[?a <? ?b]=>destruct (Nat.ltb_spec0 a b) end;try reflexivity;try lia.
Qed.
Definition flag xs := match length xs with 0=>false | S last=>
  scan (indicator_zero (live xs (count xs))) (scan_depth (length xs)) last =? 0 end.
Definition result xs:=Stage 1 (banks (scan (indicator_zero (live xs (count xs))) (scan_depth (length xs))) empty)
  (result_code (length xs)) (fun _=>Nat.b2n (flag xs)).
Lemma result_ok xs:legal_stage (result xs).
Proof. split;intros;[split;[assumption|]|assumption];destruct xs;reflexivity. Qed.
Lemma scoped_flag xs f : CompactRecords.represents xs f -> lexical_file f ->
  flag xs=scoped_file f.
Proof.
  intros Z L;assert (N:0<length xs).
  { pose proof (proj1 (file_offsets xs f) Z) as E;rewrite E,RAMLayout.emitted_size;pose proof (RAMPlacement.nonempty_size (library_node f));lia. }
  unfold flag;remember (length xs) as q eqn:Q;destruct q;[lia|].
  rewrite (scan_inclusive _ (S q) q ltac:(lia));rewrite Q;apply eq_true_iff_eq.
  rewrite Nat.eqb_eq,bad_sum_zero,(file_scope_cells xs f Z L).
  rewrite (file_count xs f Z);unfold occupied;split;intros H i B;apply H;lia.
Qed.
