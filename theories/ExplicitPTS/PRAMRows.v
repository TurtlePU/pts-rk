From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PRAMScan PRAMNames PRAMProgram
  PRAMTables PRAMClosed PRAMCompare.
Import ListNotations.

(** Adjacent address ranges of a stage's input bank. This represents
    placement of saved arrays: the same shared range is visible to
    every row, including when many rows select the same candidate. *)
Definition packed cut (a b : bank) j := if j <? cut then a j else b (j-cut).
Lemma packed_left c a b i : i<c -> packed c a b i = a i.
Proof. unfold packed; intros I; now rewrite (proj2 (Nat.ltb_lt _ _) I). Qed.
Lemma packed_right c a b i : packed c a b (c+i) = b i.
Proof.
  unfold packed; rewrite (proj2 (Nat.ltb_ge (c+i) c) ltac:(lia)); f_equal; lia.
Qed.

Definition slot_word (p : option token) := match p with None => 0 | Some t => S (token_word t) end.
Definition word_at ps i := slot_word (nth i ps None).

Definition width_code v := Publish Lane
  (Select (eqE (ReadAt LeftBank Lane) (Const 0)) (Const v) (Const 1)).
Definition widths v ps := Stage (length ps) (banks (word_at ps) empty) (width_code v) (width_bank v ps).

Lemma widths_legal v ps : legal_stage (widths v ps).
Proof.
  split; [intros i I; split; auto|intros; exact H1].
  cbn [widths write_at inputs local width_code execute eval eqE calculate fst snd output banks];
  unfold width_bank, word_at; destruct (nth i ps None); reflexivity.
Qed.

Definition unshifted n bankId i := ReadAt bankId (plusE (Const n) i).
Definition local_before n i := Select (eqE i (Const 0)) (Const 0)
  (unshifted n LeftBank (minusE i (Const 1))).
Definition shared_name n i := Select (ltE i (Const n))
  (plusE (unshifted n RightBank i) (Const 1)) (Const 0).
Definition shared_token n i := Select (ltE i (Const n)) (ReadAt RightBank i) (Const 0).

Definition mismatch_code n nb target value slack :=
  Assign MidReg (plusE (Const target) (local_before nb Lane))
  (Assign KeyReg (ReadAt LeftBank Lane)
  (Publish Lane
    (Select (eqE (Var KeyReg) (Const 0))
      (Select (eqE (shared_name n (Var MidReg)) (shared_name n (Const value)))
        (Select (eqE (shared_name n (plusE (Var MidReg) (Const slack)))
                     (shared_name n (plusE (Const value) (Const slack)))) (Const 0) (Const 1))
        (Const 1))
      (Select (eqE (minusE (Var KeyReg) (Const 1)) (shared_token n (Var MidReg)))
         (Const 0) (Const 1))))).

Definition tokens_at (text : list token) i := token_word (nth i text (rank_token 0)).
Definition row_memory w text v ps := banks
  (packed (length ps) (word_at ps) (scan (width_bank v ps) (scan_depth (length ps))))
  (packed (length text) (tokens_at text) (array (block_table w text (Nat.log2 v)))).

Definition bad w text target value v ps i :=
  if slot_test w text target value v ps i then 0 else 1.
Definition mismatches w text target value v ps :=
  Stage (length ps) (row_memory w text v ps)
    (mismatch_code (length text) (length ps) target value (v-2^Nat.log2 v))
    (bad w text target value v ps).

Lemma local_before_ok w text v ps i rho :
  eval (row_memory w text v ps) i rho (local_before (length ps) Lane) = offset v ps i.
Proof.
  unfold local_before, offset, unshifted, row_memory. cbn [eval eqE plusE minusE calculate banks].
  destruct i; [reflexivity|]; cbn [before Nat.eqb Nat.b2n].
  rewrite packed_right; now rewrite Nat.sub_succ, Nat.sub_0_r.
Qed.

Lemma shared_name_ok w text v ps i rho e :
  PRAMNames.fits w text ->
  eval (row_memory w text v ps) i rho (shared_name (length text) e) =
    padded (block_table w text (Nat.log2 v)) (eval (row_memory w text v ps) i rho e).
Proof.
  intro F; unfold shared_name, unshifted; cbn [eval ltE plusE calculate].
  unfold padded; rewrite (proj1 (valid_block_table _ _ _ F)).
  set (j:=eval _ _ _ e); destruct (j <? length text);
    cbn [Nat.b2n Nat.eqb row_memory banks]; auto.
  rewrite packed_right; unfold array; lia.
Qed.

Lemma shared_token_ok w text v ps i rho e :
  eval (row_memory w text v ps) i rho (shared_token (length text) e) =
    tokens_at text (eval (row_memory w text v ps) i rho e).
Proof.
  unfold shared_token; cbn [eval ltE calculate]; set (j := eval _ _ _ e).
  destruct (Nat.ltb_spec j (length text)); cbn [Nat.b2n Nat.eqb row_memory banks].
  - now apply packed_left.
  - unfold tokens_at; rewrite nth_overflow by lia; reflexivity.
Qed.

Lemma mismatches_legal w text target value v ps : PRAMNames.fits w text ->
  legal_stage (mismatches w text target value v ps).
Proof.
  intro F; split; [intros i I; split; auto|intros; exact H1].
  change (i<length ps) in I.
  cbn [mismatches write_at inputs local mismatch_code execute fst snd output].
  cbn [eval eqE plusE minusE calculate setreg]; rewrite local_before_ok.
  rewrite !shared_name_ok by assumption; rewrite shared_token_ok.
  cbn [eval plusE calculate setreg].
  set (m := row_memory w text v ps); assert (M : m LeftBank i = word_at ps i) by (apply packed_left; assumption).
  rewrite M; unfold bad, slot_test, word_at, range_query, tokens_at.
  destruct (nth i ps None) as [t|]; cbn [slot_word Nat.eqb Nat.b2n].
  - rewrite Nat.sub_succ, Nat.sub_0_r; destruct (token_word t =? _); reflexivity.
  - destruct (padded _ (target+offset v ps i) =? padded _ value),
      (padded _ (target+offset v ps i+(v-2^Nat.log2 v)) =? padded _ (value+(v-2^Nat.log2 v))); reflexivity.
Qed.

Definition indicator_zero (f : nat -> bool) i := if f i then 0 else 1.
Lemma bad_sum_zero f n : PRAMScan.prefix (indicator_zero f) n = 0 <->
  forall i, i<n -> f i=true.
Proof.
  induction n; [simpl; intuition lia|]; cbn [PRAMScan.prefix].
  rewrite Nat.eq_add_0, IHn; unfold indicator_zero at 1.
  destruct (f n) eqn:B; simpl; split.
  - intros [H _] i I; destruct (Nat.eq_dec i n) as [->|D]; auto; apply H; lia.
  - intros H; split; auto with arith.
  - intros [_ H]; discriminate.
  - intros H; specialize (H n ltac:(lia)); congruence.
Qed.

Definition output_flag target_len n := Publish Lane
  (Select (eqE (beforeE (Const n)) (Const 0))
    (eqE (Select (eqE (Const n) (Const 0)) (Const 0)
       (ReadAt LeftBank (minusE (Const n) (Const 1)))) (Const target_len)) (Const 0)).
Definition verdict_stage w text target t value v ps :=
  let n:=length ps in Stage 1
    (banks (scan (width_bank v ps) (scan_depth n)) (scan (bad w text target value v ps) (scan_depth n)))
    (output_flag t n) (fun _ => Nat.b2n (row_check w text target t value v ps)).

Lemma all_bits f n : forallb f (seq 0 n) = true <-> forall i, i<n -> f i=true.
Proof. rewrite forallb_forall; split; intros H i I; apply H; apply in_seq in I || apply in_seq; lia. Qed.

Lemma verdict_legal w text target t value v ps : legal_stage (verdict_stage w text target t value v ps).
Proof.
  set (n:=length ps); set (f:=slot_test w text target value v ps).
  split; [intros i I; split; auto|intros; exact H1].
  cbn [verdict_stage inputs write_at local output_flag execute output fst snd eval eqE minusE calculate];
  rewrite before_value with (v:=n) by reflexivity.
  cbn [eval eqE minusE calculate banks]; fold n.
  rewrite scan_exclusive by lia.
  set (pre := scan (width_bank v ps) (scan_depth n)).
  assert (W : (if Nat.b2n (n =? 0) =? 0 then pre (n-1) else 0) = offset v ps n).
  { unfold offset; fold n pre; destruct n; [reflexivity|]; cbn [before Nat.b2n Nat.eqb];
    now rewrite Nat.sub_succ, Nat.sub_0_r. }
  rewrite W; unfold row_check; fold n f.
  change (Nat.b2n ((offset v ps n =? t) && forallb f (seq 0 n)) =
    if Nat.b2n (PRAMScan.prefix (indicator_zero f) n =? 0) =? 0
    then 0 else Nat.b2n (offset v ps n =? t)).
  destruct (PRAMScan.prefix (indicator_zero f) n =? 0) eqn:B; simpl Nat.b2n; simpl Nat.eqb.
  - apply Nat.eqb_eq in B; pose proof (proj2 (all_bits f n) (proj1 (bad_sum_zero f n) B)) as U; rewrite U, andb_true_r; reflexivity.
  - assert (R : forallb f (seq 0 n)=false).
    { destruct (forallb f (seq 0 n)) eqn:E; auto; exfalso; pose proof (proj2 (bad_sum_zero f n) (proj1 (all_bits f n) E)) as U;
      rewrite U in B; discriminate. }
    now rewrite R, andb_false_r.
Qed.

Definition row_stages w text target t value v ps :=
  let n := length ps in
  [widths v ps] ++ scan_stages (width_bank v ps) n (scan_depth n) ++
  [mismatches w text target value v ps] ++ scan_stages (bad w text target value v ps) n (scan_depth n) ++
  [verdict_stage w text target t value v ps].

Theorem row_pram w text target t value v ps : PRAMNames.fits w text ->
  let n := length ps in let R := row_stages w text target t value v ps in
  Forall legal_stage R /\ work R <= 200*(n+1)*(scan_depth n+1) /\
  span R <= 200*(scan_depth n+1).
Proof.
  intros F n R; unfold R, row_stages.
  pose proof (scan_costs (width_bank v ps) n (scan_depth n)) as [UW UT].
  pose proof (scan_costs (bad w text target value v ps) n (scan_depth n)) as [BW BT].
  split.
  - repeat rewrite Forall_app; intuition (auto using Forall_cons, Forall_nil, scan_stages_legal,
       widths_legal, mismatches_legal, verdict_legal).
  - rewrite !work_app, !span_app.
    set (a := widths v ps); set (b := mismatches w text target value v ps); set (c := verdict_stage w text target t value v ps).
    pose proof (stage_work_bound a) as A; pose proof (stage_span_bound a) as X.
    pose proof (stage_work_bound b) as B; pose proof (stage_span_bound b) as Y.
    pose proof (stage_work_bound c) as C; pose proof (stage_span_bound c) as Z.
    cbn [a b c widths width_code mismatches mismatch_code local_before beforeE verdict_stage
      output_flag unshifted shared_token shared_name lanes local budget expression_bound plusE eqE
      minusE ltE Nat.add Nat.max] in A,B,C,X,Y,Z.
    fold n in A,B |- *.
    change ((stage_work a+0)+(work (scan_stages (width_bank v ps) n (scan_depth n))+
      ((stage_work b+0)+(work (scan_stages (bad w text target value v ps) n (scan_depth n))+
       (stage_work c+0)))) <= 200*(n+1)*(scan_depth n+1) /\
      (stage_span a+0)+(span (scan_stages (width_bank v ps) n (scan_depth n))+
      ((stage_span b+0)+(span (scan_stages (bad w text target value v ps) n (scan_depth n))+
       (stage_span c+0)))) <= 200*(scan_depth n+1)).
    nia.
Qed.
