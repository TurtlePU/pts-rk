From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ParallelJudgments PRAMScan PRAMProgram.
Import ListNotations.

(** One opener precedes each product domain, its closer separates domain
    from codomain. Other explicit constructors stop the product component. *)
Inductive event := down | up | number (v : option nat).
Fixpoint events (q : ranks) : list event := match q with
  | boundary r => [number r] | products a b => down :: events a ++ up :: events b end.
Definition opens x := match x with down => 1 | _ => 0 end.
Definition closes x := match x with up => 1 | _ => 0 end.
Definition input_count (getter : event -> nat) xs := fold_right (fun x n => getter x+n) 0 xs.
Lemma count_app getter xs ys : input_count getter (xs++ys) = input_count getter xs+input_count getter ys.
Proof. induction xs; simpl; lia. Qed.
Lemma event_balance q : input_count opens (events q) = input_count closes (events q).
Proof.
  induction q; cbn [events input_count fold_right opens closes]; [reflexivity|].
  change (1+input_count opens (events q1 ++ up :: events q2) = 0+input_count closes (events q1 ++ up :: events q2)).
  rewrite !count_app; change (1+(input_count opens (events q1)+(0+input_count opens (events q2))) = 0+(input_count closes (events q1)+(1+input_count closes (events q2)))); lia.
Qed.
Lemma event_length q : 0 < length (events q) <= 2 * rank_nodes q.
Proof. induction q; cbn [events length rank_nodes]; rewrite ?length_app; simpl; lia. Qed.

(** Zero reports a failed sort demand. A positive word is one plus the
    rank. The neutral element represents rank zero. *)
Definition combine x y := if (x =? 0) || (y =? 0) then 0 else Nat.max x y.
Lemma neutral_l x : combine 1 x = x.
Proof. destruct x; reflexivity. Qed.
Lemma neutral_r x : combine x 1 = x.
Proof. destruct x; cbn [combine Nat.eqb orb Nat.max]; lia. Qed.
Lemma associative x y z : combine (combine x y) z = combine x (combine y z).
Proof. destruct x,y,z; cbn [combine Nat.eqb orb Nat.max]; lia. Qed.
Definition aggregate := fold_right combine 1.
Lemma aggregate_app xs ys : aggregate (xs++ys) = combine (aggregate xs) (aggregate ys).
Proof. induction xs; simpl; [symmetry;apply neutral_l|rewrite IHxs; apply eq_sym,associative]. Qed.
Definition ranked depth r := match r with None => 0 | Some v => S (v+depth) end.
Definition score a b e := match e with number r => ranked (a-b) r | _ => 1 end.
Fixpoint scores a b xs := match xs with [] => [] | e::rest =>
  score a b e :: scores (a+opens e) (b+closes e) rest end.
Lemma scores_app xs ys : forall a b, scores a b (xs++ys) = scores a b xs ++
  scores (a+input_count opens xs) (b+input_count closes xs) ys.
Proof. induction xs; cbn; intros; rewrite ?Nat.add_0_r, ?IHxs, ?Nat.add_assoc; reflexivity. Qed.
Lemma rank_formula q : forall a b, b <= a ->
  aggregate (scores a b (events q)) = ranked (a-b) (rank_value q).
Proof.
  induction q; intros x y H; cbn [events scores score aggregate fold_right rank_value]; [apply neutral_r|].
  rewrite neutral_l, scores_app, aggregate_app; cbn [scores score aggregate fold_right]; rewrite neutral_l.
  rewrite IHq1 by (cbn [opens closes];lia).
  pose proof (event_balance q1).
  rewrite IHq2 by (cbn [opens closes];lia).
  cbn [opens closes]; destruct (rank_value q1), (rank_value q2); unfold ranked,combine; cbn [Nat.eqb orb]; lia.
Qed.

Definition tag e := match e with down => 0 | up => 1 | number None => 2 | number (Some _) => 3 end.
Definition payload e := match e with number (Some r) => r | _ => 0 end.
Definition cell xs i := nth i xs down.
Definition flags f xs : bank := fun i => f (cell xs i).
Definition flag_code t := Publish Lane (eqE (ReadAt LeftBank Lane) (Const t)).
Definition flag_stage f t xs := Stage (length xs) (banks (flags tag xs) empty) (flag_code t) (flags f xs).
Lemma flags_legal xs : legal_stage (flag_stage opens 0 xs) /\ legal_stage (flag_stage closes 1 xs).
Proof.
  split; split; [intros i I|intros;exact H1|intros i I|intros;exact H1];
    unfold flag_stage, flag_code,write_at; cbn [output fst snd inputs local execute eval eqE calculate banks];
    unfold flags; destruct (cell xs i) as [| |[v|]]; simpl; auto.
Qed.
Lemma prefix_counts xs i f : i <= length xs -> prefix (flags f xs) i = input_count f (firstn i xs).
Proof.
  revert i; induction xs as [|x xs IH]; intros [|i] I; cbn [length] in I; try lia; try reflexivity.
  change (prefix (flags f (x::xs)) (S i) = f x+input_count f (firstn i xs)).
  rewrite <- IH by lia; apply PRAMRadix.prefix_shift.
Qed.
Definition difference_code := Publish Lane (minusE (ReadAt LeftBank Lane) (ReadAt RightBank Lane)).
Definition depth_stage xs := let n := length xs in let r := scan_depth n in Stage n
  (banks (scan (flags opens xs) r) (scan (flags closes xs) r)) difference_code
  (fun i => scan (flags opens xs) r i - scan (flags closes xs) r i).
Lemma depth_legal xs : legal_stage (depth_stage xs).
Proof. split; intros; [split;[assumption|reflexivity]|assumption]. Qed.

(** The payload bank uses 0 for an opener or closer, 1 for a failed rank,
    and r+2 for rank r. This is obtained pointwise from tag and payload. *)
Definition packed e := match e with number None => 1 | number (Some r) => 2+r | _ => 0 end.
Definition pack_code := let k := ReadAt LeftBank Lane in Publish Lane
  (Select (ltE k (Const 2)) (Const 0) (Select (eqE k (Const 2)) (Const 1) (plusE (Const 2) (ReadAt RightBank Lane)))).
Definition pack_stage xs := Stage (length xs) (banks (flags tag xs) (flags payload xs)) pack_code (flags packed xs).
Lemma pack_legal xs : legal_stage (pack_stage xs).
Proof.
  split; intros; [split; [assumption|]|assumption]; unfold pack_stage,pack_code,write_at;
    cbn [output fst snd inputs local execute eval ltE eqE plusE calculate banks]; unfold flags;
    destruct (cell xs i) as [| |[v|]]; reflexivity.
Qed.
Definition value_code := let p := ReadAt LeftBank Lane in Publish Lane
  (Select (eqE p (Const 0)) (Const 1) (Select (eqE p (Const 1)) (Const 0)
     (plusE (minusE p (Const 1)) (ReadAt RightBank Lane)))).
Definition value_stage xs := Stage (length xs) (banks (flags packed xs) (output (depth_stage xs))) value_code
  (fun i => score (input_count opens (firstn i xs)) (input_count closes (firstn i xs)) (cell xs i)).
Lemma counts_next xs f i : i < length xs -> input_count f (firstn (S i) xs) =
  input_count f (firstn i xs) + f (cell xs i).
Proof. intro I; rewrite <- !prefix_counts by lia; reflexivity. Qed.
Lemma value_legal xs : legal_stage (value_stage xs).
Proof.
  split; intros; [split; [assumption|]|assumption].
  change (i < length xs) in H.
  unfold write_at,value_stage,value_code,depth_stage;
    cbn [output inputs local fst snd banks execute eval eqE plusE minusE calculate];
    rewrite !scan_inclusive by assumption; rewrite !prefix_counts by lia; rewrite !counts_next by assumption.
  unfold flags; destruct (cell xs i) as [| |[v|]]; cbn [score ranked packed opens closes Nat.eqb Nat.b2n Nat.sub Nat.add]; lia.
Qed.
Lemma score_address xs : forall i a b, i < length xs ->
  nth i (scores a b xs) 1 = score (a+input_count opens (firstn i xs)) (b+input_count closes (firstn i xs)) (cell xs i).
Proof.
  induction xs; intros [|i] x y I; simpl in I; try lia; cbn [cell scores nth firstn input_count fold_right];
    [rewrite !Nat.add_0_r; reflexivity|].
  rewrite IHxs by lia; rewrite !Nat.add_assoc; reflexivity.
Qed.

Fixpoint partial (f : bank) n k i := match k with 0 => if i <? n then f i else 1 | S j =>
  combine (partial f n j i) (partial f n j (i+2^j)) end.
Definition range (f : bank) n start w := map (fun i => if i <? n then f i else 1) (seq start w).
Lemma partial_range f n k : forall i, partial f n k i = aggregate (range f n i (2^k)).
Proof.
  induction k; intro i; cbn [partial]; [simpl; rewrite neutral_r; reflexivity|].
  rewrite Nat.pow_succ_r'; replace (2*2^k) with (2^k+2^k) by lia.
  unfold range; rewrite seq_app,map_app,aggregate_app; rewrite !IHk; reflexivity.
Qed.
Lemma outside f n k : forall i, n<=i -> partial f n k i = 1.
Proof. induction k; intros; cbn [partial]; [destruct (Nat.ltb_spec0 i n);auto;lia|rewrite !IHk by lia; reflexivity]. Qed.
Definition old f n k i := if i <? n then partial f n k i else 1.
Definition join_code n d := let x := ReadAt LeftBank Lane in let j := plusE Lane (Const d) in
  let y := Select (ltE j (Const n)) (ReadAt LeftBank j) (Const 1) in
  Publish Lane (Select (eqE x (Const 0)) (Const 0) (Select (eqE y (Const 0)) (Const 0)
       (Select (ltE x y) y x))).
Definition join_stage f n k := Stage n (banks (old f n k) empty) (join_code n (2^k)) (partial f n (S k)).
Lemma join_legal f n k : legal_stage (join_stage f n k).
Proof.
  split; intros; [split;[assumption|]|assumption].
  unfold write_at,join_stage,join_code; cbn [output inputs local fst snd execute eval ltE plusE eqE calculate banks partial].
  change (i<n) in H; unfold old,combine; rewrite (proj2 (Nat.ltb_lt _ _) H).
  destruct (Nat.ltb_spec0 (i+2^k) n); [|rewrite (outside f n k (i+2^k)) by lia];
    destruct (partial f n k i); try destruct (partial f n k (i+2^k)); cbn [Nat.eqb orb Nat.b2n];
    repeat match goal with |- context[?a <? ?b] => destruct (Nat.ltb_spec0 a b) end; cbn [Nat.b2n Nat.eqb]; lia.
Qed.
Fixpoint join_stages f n k := match k with 0 => [] | S j => join_stages f n j ++ [join_stage f n j] end.
Lemma join_cost f n k : Forall legal_stage (join_stages f n k) /\ work (join_stages f n k) <= 80*n*k /\ span (join_stages f n k) <= 80*k.
Proof.
  induction k as [|k [L [W T]]]; [cbn;split;[constructor|lia]|].
  cbn [join_stages]; rewrite Forall_app,work_app,span_app; pose proof (stage_work_bound (join_stage f n k));
    pose proof (stage_span_bound (join_stage f n k)); cbn [join_stage lanes local join_code budget expression_bound plusE ltE eqE Nat.max Nat.add] in *.
  split; [split;[auto|constructor;[apply join_legal|constructor]]|].
  change (work (join_stages f n k)+(stage_work (join_stage f n k)+0)<=80*n*S k /\
    span (join_stages f n k)+(stage_span (join_stage f n k)+0)<=80*S k); nia.
Qed.

Lemma scores_length xs : forall a b, length (scores a b xs) = length xs.
Proof. induction xs; cbn; intros; rewrite ?IHxs; reflexivity. Qed.
Lemma enumerate_scores xs : range (output (value_stage xs)) (length xs) 0 (length xs) = scores 0 0 xs.
Proof.
  unfold range; apply nth_ext with (d:=1) (d':=1); [rewrite length_map,length_seq,scores_length; reflexivity|].
  intros i I; rewrite length_map,length_seq in I.
  rewrite (nth_indep _ _ (if 0 <? length xs then output (value_stage xs) 0 else 1)) by (rewrite length_map,length_seq;exact I).
  rewrite (map_nth (fun j => if j <? length xs then output (value_stage xs) j else 1) _ 0),seq_nth by assumption; cbn [Nat.add]; rewrite (proj2 (Nat.ltb_lt _ _) I),score_address by auto; reflexivity.
Qed.
Lemma outside_range f n k : forall start, n<=start -> aggregate (range f n start k) = 1.
Proof. induction k; intro start; intro I; [reflexivity|]. unfold range; cbn [seq map aggregate fold_right].
  destruct (Nat.ltb_spec0 start n); [lia|rewrite neutral_l;apply IHk;lia].
Qed.
Lemma root_rank q : let xs := events q in let n := length xs in
  partial (output (value_stage xs)) n (scan_depth n) 0 = ranked 0 (rank_value q).
Proof.
  intros xs n; rewrite partial_range.
  replace (2^scan_depth n) with (n+(2^scan_depth n-n)) by (pose proof (covers n);lia).
  unfold range; rewrite seq_app,map_app,aggregate_app; fold (range (output (value_stage xs)) n n (2^scan_depth n-n)).
  change (combine (aggregate (range (output (value_stage xs)) n 0 n)) (aggregate (range (output (value_stage xs)) n n (2^scan_depth n-n))) = ranked 0 (rank_value q)); rewrite (outside_range _ n _ n ltac:(lia)); rewrite neutral_r; unfold n; rewrite enumerate_scores; apply (rank_formula q 0 0); lia.
Qed.

Definition rank_stages xs := let n := length xs in let k := scan_depth n in
  [flag_stage opens 0 xs;flag_stage closes 1 xs;pack_stage xs] ++
  scan_stages (flags opens xs) n k ++ scan_stages (flags closes xs) n k ++
  [depth_stage xs;value_stage xs] ++ join_stages (output (value_stage xs)) n k.
Theorem rank_pram q : let xs := events q in let n := length xs in let k := scan_depth n in
  Forall legal_stage (rank_stages xs) /\
  work (rank_stages xs) <= 160 * n * (1+k) /\ span (rank_stages xs) <= 160 * (1+k) /\
  exists final, In final (rank_stages xs) /\ output final 0 = ranked 0 (rank_value q).
Proof.
  intros xs n k; unfold rank_stages; fold n k.
  destruct (flags_legal xs) as [A B]; destruct (join_cost (output (value_stage xs)) n k) as [J [W D]].
  split.
  - repeat rewrite Forall_app; intuition (auto using Forall_nil, Forall_cons, scan_stages_legal, pack_legal,depth_legal,value_legal).
  - destruct (scan_costs (flags opens xs) n k) as [U V], (scan_costs (flags closes xs) n k) as [X Y].
    assert (C : forall s, In s [flag_stage opens 0 xs; flag_stage closes 1 xs;pack_stage xs;depth_stage xs;value_stage xs] ->
      stage_work s <= n*30 /\ stage_span s <= 30).
    { intros s I; pose proof (stage_work_bound s); pose proof (stage_span_bound s); repeat destruct I as [<-|I];
      try contradiction; cbn [flag_stage flag_code pack_stage pack_code depth_stage difference_code value_stage value_code eqE minusE ltE plusE
        local lanes budget expression_bound Nat.add Nat.max] in *; unfold n; lia. }
    pose proof (C _ (or_introl eq_refl)); pose proof (C _ (or_intror (or_introl eq_refl)));
    pose proof (C _ (or_intror (or_intror (or_introl eq_refl))));
    pose proof (C _ (or_intror (or_intror (or_intror (or_introl eq_refl)))));
    pose proof (C _ (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))).
    rewrite !work_app, !span_app; cbn [work span fold_right] in *.
    split; [nia|split;[nia|]].
    exists (join_stage (output (value_stage xs)) n (Nat.log2 n)); split.
    + do 4 (apply in_or_app; right); unfold k, scan_depth; cbn [join_stages]; apply in_or_app; right; simpl; auto.
    + apply root_rank.
Qed.
