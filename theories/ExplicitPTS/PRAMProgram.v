From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMRadix PRAMNames.
Import ListNotations.

(** Instructions executed by one lane. Memory operands refer to the
    two read-only input banks of this stage. All writes go to a fresh
    bank after the last lane finishes. Immediate parameters are shared
    stage constants. *)
Inductive source := LeftBank | RightBank.
Inductive reg := LowReg | HighReg | MidReg | KeyReg | PivotReg.
Definition registers := reg -> nat.
Definition setreg (r : reg) v (rho : registers) : registers :=
  fun s => match r,s with
    | LowReg,LowReg | HighReg,HighReg | MidReg,MidReg
    | KeyReg,KeyReg | PivotReg,PivotReg => v | _,_ => rho s end.

Inductive arithmetic := Plus | Minus | Times | Smaller | Same | Bit.
Definition calculate op x y :=
  match op with
  | Plus => x+y | Minus => x-y | Times => x*y
  | Smaller => Nat.b2n (x <? y) | Same => Nat.b2n (x =? y)
  | Bit => Nat.b2n (Nat.testbit x y)
  end.

Inductive expr :=
| Const (x : nat) | Lane | Var (r : reg) | Half (a : expr)
| ReadAt (s : source) (a : expr)
| Calc (op : arithmetic) (a b : expr)
| Select (c a b : expr).

Definition memory := source -> bank.
Definition banks (x y : bank) : memory := fun s =>
  match s with LeftBank => x | RightBank => y end.
Definition array (xs : list nat) : bank := fun i => nth i xs 0.
Definition empty : bank := fun _ => 0.

Fixpoint eval (m : memory) (i : nat) (rho : registers) e :=
  match e with
  | Const x => x | Lane => i | Var r => rho r
  | Half a => eval m i rho a / 2
  | ReadAt s a => m s (eval m i rho a)
  | Calc op a b => calculate op (eval m i rho a) (eval m i rho b)
  | Select c a b =>
    if eval m i rho c =? 0 then eval m i rho b else eval m i rho a
  end.

(** The cost of the selected branch is charged. Register and immediate
    access also count as instructions. *)
Fixpoint expression_steps m i rho e :=
  match e with
  | Const _ | Lane | Var _ => 1
  | Half a | ReadAt _ a => S (expression_steps m i rho a)
  | Calc _ a b => S (expression_steps m i rho a + expression_steps m i rho b)
  | Select c a b => S (expression_steps m i rho c +
    if eval m i rho c =? 0 then expression_steps m i rho b else expression_steps m i rho a)
  end.

Fixpoint expression_bound e :=
  match e with
  | Const _ | Lane | Var _ => 1
  | Half a | ReadAt _ a => S (expression_bound a)
  | Calc _ a b => S (expression_bound a + expression_bound b)
  | Select c a b => S (expression_bound c + Nat.max (expression_bound a) (expression_bound b))
  end.

Lemma expression_bounded m i rho e : expression_steps m i rho e <= expression_bound e.
Proof. induction e; simpl; try lia; destruct (_ =? 0); lia. Qed.

Inductive program :=
| Publish (address value : expr)
| Assign (r : reg) (e : expr) (p : program)
| Branch (c : expr) (yes no : program).

Fixpoint execute m i rho p : nat*nat :=
  match p with
  | Publish a v => (eval m i rho a, eval m i rho v)
  | Assign r e p => execute m i (setreg r (eval m i rho e) rho) p
  | Branch c y n => if eval m i rho c =? 0 then execute m i rho n else execute m i rho y
  end.

Fixpoint instructions m i rho p :=
  match p with
  | Publish a b => S (expression_steps m i rho a + expression_steps m i rho b)
  | Assign r e p => S (expression_steps m i rho e +
      instructions m i (setreg r (eval m i rho e) rho) p)
  | Branch c y n => S (expression_steps m i rho c +
      if eval m i rho c =? 0 then instructions m i rho n else instructions m i rho y)
  end.

Fixpoint budget p :=
  match p with
  | Publish a b => S (expression_bound a + expression_bound b)
  | Assign _ e p => S (expression_bound e + budget p)
  | Branch c y n => S (expression_bound c + Nat.max (budget y) (budget n))
  end.

Lemma instructions_bounded m i rho p : instructions m i rho p <= budget p.
Proof.
  revert rho; induction p; intro rho; simpl.
  - pose proof (expression_bounded m i rho address).
    pose proof (expression_bounded m i rho value); lia.
  - specialize (IHp (setreg r (eval m i rho e) rho)).
    pose proof (expression_bounded m i rho e); lia.
  - pose proof (expression_bounded m i rho c).
    specialize (IHp1 rho); specialize (IHp2 rho); destruct (_ =? 0); lia.
Qed.

Record stage := Stage {
  lanes : nat; inputs : memory; local : program; output : bank
}.
Definition initialized : registers := fun _ => 0.
Definition write_at s i := execute (inputs s) i initialized (local s).
Definition legal_stage s :=
  (forall i, i < lanes s ->
    fst (write_at s i) < lanes s /\ output s (fst (write_at s i)) = snd (write_at s i)) /\
  (forall i j, i < lanes s -> j < lanes s -> fst (write_at s i) = fst (write_at s j) -> i=j).

Definition stage_work s := volume (fun i => instructions (inputs s) i initialized (local s)) (lanes s).
Definition stage_span s := max_cost (fun i => instructions (inputs s) i initialized (local s)) (lanes s).
Definition work (ss : list stage) := fold_right (fun s a => stage_work s + a) 0 ss.
Definition span (ss : list stage) := fold_right (fun s a => stage_span s + a) 0 ss.

Lemma stage_work_bound s : stage_work s <= lanes s * budget (local s).
Proof. apply volume_bound; intros; apply instructions_bounded. Qed.
Lemma stage_span_bound s : stage_span s <= budget (local s).
Proof. apply max_cost_bound; intros; apply instructions_bounded. Qed.

Lemma work_cons s ss : work (s::ss)=stage_work s+work ss.
Proof. reflexivity. Qed.
Lemma span_cons s ss : span (s::ss)=stage_span s+span ss.
Proof. reflexivity. Qed.

Lemma work_app xs ys : work (xs++ys) = work xs + work ys.
Proof. induction xs; simpl; unfold work in *; simpl in *; lia. Qed.
Lemma span_app xs ys : span (xs++ys) = span xs + span ys.
Proof. induction xs; simpl; unfold span in *; simpl in *; lia. Qed.

Definition ltE := Calc Smaller.
Definition eqE := Calc Same.
Definition plusE := Calc Plus.
Definition minusE := Calc Minus.
Definition bitE r := Calc Bit (ReadAt LeftBank Lane) (Const r).
Definition zero_indicator r := Publish Lane (Select (bitE r) (Const 0) (Const 1)).
Definition scan_code d := Publish Lane
  (Select (ltE Lane (Const d)) (ReadAt LeftBank Lane)
    (plusE (ReadAt LeftBank Lane) (ReadAt LeftBank (minusE Lane (Const d))))).
Definition beforeE index := Select (eqE index (Const 0)) (Const 0)
  (ReadAt RightBank (minusE index (Const 1))).
Definition scatter_code n r := Publish
  (Select (bitE r)
    (plusE (beforeE (Const n)) (minusE Lane (beforeE Lane))) (beforeE Lane))
  (ReadAt LeftBank Lane).

Lemma before_value x v m i rho : eval m i rho x = v ->
  eval m i rho (beforeE x) = before (m RightBank) v.
Proof.
  intro E; cbn [beforeE eval eqE minusE calculate]; rewrite E.
  destruct v; simpl; now rewrite ?Nat.sub_0_r.
Qed.

Lemma scan_value n d input :
  legal_stage (Stage n (banks input empty) (scan_code d) (scan_round d input)).
Proof.
  split; [intros i I|intros; exact H1].
  cbn [write_at local inputs execute eval initialized] in *; unfold write_at; cbn [inputs local scan_code execute eval ltE minusE plusE calculate banks fst snd output].
  split; auto; unfold scan_round.
  destruct (Nat.ltb_spec i d), (Nat.leb_spec d i); simpl; try lia; reflexivity.
Qed.

Fixpoint scan_stages input n r :=
  match r with 0 => [] | S t => scan_stages input n t ++
    [Stage n (banks (scan input t) empty) (scan_code (2^t)) (scan input (S t))] end.

Lemma scan_stages_legal input n r : Forall legal_stage (scan_stages input n r).
Proof.
  induction r; simpl; [constructor|]; apply Forall_app; split; auto.
  constructor; [apply scan_value|constructor].
Qed.
Lemma scan_costs input n r :
  work (scan_stages input n r) <= 16*n*r /\ span (scan_stages input n r) <= 16*r.
Proof.
  induction r; [simpl; unfold work, span; simpl; lia|].
  cbn [scan_stages]; rewrite work_app, span_app.
  set (s := Stage _ _ _ _).
  change (work (scan_stages input n r) + (stage_work s+0) <= 16*n*(S r) /\
          span (scan_stages input n r) + (stage_span s+0) <= 16*S r).
  pose proof (stage_work_bound s) as W; pose proof (stage_span_bound s) as T.
  cbn [s lanes local budget scan_code expression_bound ltE plusE minusE Nat.max Nat.add] in W,T; nia.
Qed.

Definition indicator_stage r xs :=
  Stage (length xs) (banks (array xs) empty) (zero_indicator r)
    (zeros (lane_bit (fun x => Nat.testbit x r) xs)).

Definition scatter_stage r xs :=
  let n := length xs in
  let bit x := Nat.testbit x r in
  let counts := scan (zeros (lane_bit bit xs)) (scan_depth n) in
  Stage n (banks (array xs) counts) (scatter_code n r) (array (partition_bank bit xs)).

Lemma indicator_legal r xs : legal_stage (indicator_stage r xs).
Proof.
  split; [intros i I|intros; exact H1]; split; auto.
  cbn [indicator_stage output write_at inputs local execute eval zero_indicator bitE banks
    calculate fst snd]; unfold lane_bit, zeros, array; destruct (Nat.testbit (nth i xs 0) r); reflexivity.
Qed.

Lemma scatter_effect r xs i : write_at (scatter_stage r xs) i =
  (scatter_address (length xs) (lane_bit (fun x => Nat.testbit x r) xs) i, nth i xs 0).
Proof.
  unfold write_at, scatter_stage, scatter_code.
  cbn [inputs local execute eval bitE plusE minusE calculate].
  rewrite !before_value with (v:=i) by reflexivity ||
    idtac.
  set (m := banks _ _).
  assert (BE : forall e v, eval m i initialized e = v ->
    eval m i initialized (beforeE e) = before (m RightBank) v) by
    (intros; now apply before_value).
  rewrite ?(BE Lane i eq_refl), ?(BE (Const (length xs)) (length xs) eq_refl).
  unfold scatter_address, lane_bit; unfold m; cbn [banks]; unfold array.
  destruct (Nat.testbit (nth i xs 0) r); reflexivity.
Qed.

Lemma scatter_legal r xs : legal_stage (scatter_stage r xs).
Proof.
  set (n := length xs); set (bit := fun x => Nat.testbit x r).
  split.
  - intros i I; change (i<n) in I; rewrite scatter_effect.
    cbn [fst snd output scatter_stage]; fold n bit.
    pose proof (two_ranges n (lane_bit bit xs) i I) as R.
    split.
    + rewrite scatter_address_correct by assumption.
      pose proof (rank0_bound (lane_bit bit xs) n); change (destination n (lane_bit bit xs) i < n); destruct (lane_bit bit xs i); lia.
    + unfold array; apply nth_error_nth, scatter_writes_partition.
      apply nth_error_nth'; exact I.
  - intros i j I J; rewrite !scatter_effect; cbn [fst]; apply exclusive_scatter; assumption.
Qed.

Definition bit_stages r xs :=
  let n := length xs in
  [indicator_stage r xs] ++
    scan_stages (zeros (lane_bit (fun x => Nat.testbit x r) xs)) n (scan_depth n) ++
    [scatter_stage r xs].

Lemma bit_stages_legal r xs : Forall legal_stage (bit_stages r xs).
Proof.
  unfold bit_stages; constructor; [apply indicator_legal|].
  apply Forall_app; split; [apply scan_stages_legal|constructor; [apply scatter_legal|constructor]].
Qed.

Lemma bit_costs r xs :
  let n := length xs in
  work (bit_stages r xs) <= n*(40+16*scan_depth n) /\
  span (bit_stages r xs) <= 40+16*scan_depth n.
Proof.
  intros n.
  pose proof (scan_costs (zeros (lane_bit (fun x => Nat.testbit x r) xs)) n (scan_depth n)) as [SW ST].
  pose proof (stage_work_bound (indicator_stage r xs)) as IW.
  pose proof (stage_span_bound (indicator_stage r xs)) as IT.
  pose proof (stage_work_bound (scatter_stage r xs)) as GW.
  pose proof (stage_span_bound (scatter_stage r xs)) as GT.
  cbn [indicator_stage scatter_stage local lanes budget expression_bound Nat.add Nat.max
    scatter_code zero_indicator bitE plusE minusE beforeE eqE] in IW, IT, GW, GT.
  unfold bit_stages; rewrite !work_app, !span_app.
  change ((stage_work (indicator_stage r xs)+0) +
    (work (scan_stages (zeros (lane_bit (fun x => Nat.testbit x r) xs)) n (scan_depth n)) +
    (stage_work (scatter_stage r xs)+0)) <= n*(40+16*scan_depth n) /\
    (stage_span (indicator_stage r xs)+0) +
    (span (scan_stages (zeros (lane_bit (fun x => Nat.testbit x r) xs)) n (scan_depth n)) +
    (stage_span (scatter_stage r xs)+0)) <= 40+16*scan_depth n).
  fold n in IW, IT, GW, GT; nia.
Qed.

Fixpoint radix_stages w xs :=
  match w with 0 => [] | S t => radix_stages t xs ++ bit_stages t (radix t xs) end.

Theorem radix_realized w xs :
  Forall legal_stage (radix_stages w xs) /\
  work (radix_stages w xs) <= length xs * w * (40+16*scan_depth (length xs)) /\
  span (radix_stages w xs) <= w*(40+16*scan_depth (length xs)).
Proof.
  induction w as [|w [L [W T]]]; cbn [radix_stages].
  - split; [constructor|]; unfold work, span; simpl; lia.
  - split; [apply Forall_app; split; [assumption|apply bit_stages_legal]|].
    rewrite work_app, span_app.
    pose proof (bit_costs w (radix w xs)) as H.
    cbv zeta in H; rewrite <- (Permutation.Permutation_length (radix_permutation w xs)) in H; nia.
Qed.

Fixpoint search_code fuel :=
  match fuel with
  | 0 => Publish Lane (Var LowReg)
  | S r =>
    Assign MidReg (plusE (Var LowReg) (Half (minusE (Var HighReg) (Var LowReg))))
    (Assign PivotReg (ReadAt RightBank (Var MidReg))
    (Branch (eqE (Var PivotReg) (Var KeyReg)) (Publish Lane (Var MidReg))
      (Assign LowReg (Select (ltE (Var PivotReg) (Var KeyReg))
          (plusE (Var MidReg) (Const 1)) (Var LowReg))
      (Assign HighReg (Select (ltE (Var KeyReg) (Var PivotReg))
          (Var MidReg) (Var HighReg)) (search_code r)))))
  end.

Definition search_program n := Assign KeyReg (ReadAt LeftBank Lane)
  (Assign LowReg (Const 0) (Assign HighReg (Const n) (search_code (scan_depth n)))).

Lemma search_correct fuel m i rho sorted :
  m RightBank = array sorted ->
  execute m i rho (search_code fuel) =
   (i, probe fuel sorted (rho KeyReg) (rho LowReg) (rho HighReg)).
Proof.
  intro M; revert rho; induction fuel; intro rho; [reflexivity|].
  cbn [search_code execute eval eqE ltE minusE plusE calculate setreg probe].
  set (p := nth _ sorted 0); rewrite M; unfold array; fold p.
  destruct (Nat.compare_spec p (rho KeyReg)) as [E|L|G].
  - rewrite (proj2 (Nat.eqb_eq _ _) E); reflexivity.
  - rewrite (proj2 (Nat.eqb_neq p (rho KeyReg)) ltac:(lia)); simpl Nat.b2n.
    rewrite IHfuel; cbn [setreg]; rewrite (proj2 (Nat.ltb_lt _ _) L),
      (proj2 (Nat.ltb_ge (rho KeyReg) p) ltac:(lia)); cbn [Nat.b2n Nat.eqb]; rewrite Nat.add_1_r; reflexivity.
  - rewrite (proj2 (Nat.eqb_neq p (rho KeyReg)) ltac:(lia)); simpl Nat.b2n.
    rewrite IHfuel; cbn [setreg]; rewrite (proj2 (Nat.ltb_ge p (rho KeyReg)) ltac:(lia)),
      (proj2 (Nat.ltb_lt _ _) G); reflexivity.
Qed.

Lemma search_budget fuel : budget (search_code fuel) <= 35*fuel+3.
Proof.
  induction fuel; cbn [search_code budget expression_bound eqE ltE plusE minusE] in *; lia.
Qed.

Definition search_stage w xs := Stage (length xs) (banks (array xs) (array (radix w xs)))
  (search_program (length xs)) (array (compressed w xs)).

Lemma search_stage_legal w xs : legal_stage (search_stage w xs).
Proof.
  unfold legal_stage, write_at, search_stage, search_program.
  cbn [inputs local lanes execute eval banks output].
  assert (E : forall i, let m := banks (array xs) (array (radix w xs)) in
    execute m i
      (setreg HighReg (length xs) (setreg LowReg 0 (setreg KeyReg (array xs i) initialized)))
      (search_code (scan_depth (length xs))) =
    (i,probe (scan_depth (length xs)) (radix w xs) (array xs i) 0 (length xs))).
  { intros; apply search_correct; reflexivity. }
  split; intros; rewrite ?E in *; cbn [fst snd] in *; auto.
  split; auto. unfold array, compressed; rewrite (read_map _ _ 0) by assumption; reflexivity.
Qed.

Definition group_stages w xs := radix_stages w xs ++ [search_stage w xs].
Definition group_depth n w := w*(40+16*scan_depth n)+35*scan_depth n+12.

Theorem group_realized w xs :
  Forall legal_stage (group_stages w xs) /\
  work (group_stages w xs) <= length xs * group_depth (length xs) w /\
  span (group_stages w xs) <= group_depth (length xs) w.
Proof.
  destruct (radix_realized w xs) as [L [W T]]; unfold group_stages; split.
  - apply Forall_app; split; auto; constructor; [apply search_stage_legal|constructor].
  - rewrite work_app, span_app.
    change (work (radix_stages w xs)+(stage_work (search_stage w xs)+0) <= length xs * group_depth (length xs) w /\
            span (radix_stages w xs)+(stage_span (search_stage w xs)+0) <= group_depth (length xs) w).
    pose proof (stage_work_bound (search_stage w xs)) as X.
    pose proof (stage_span_bound (search_stage w xs)) as Y.
    cbn [search_stage lanes local search_program budget expression_bound] in X,Y.
    pose proof (search_budget (scan_depth (length xs))); unfold group_depth; nia.
Qed.
