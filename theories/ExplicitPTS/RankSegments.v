From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ParallelJudgments ParallelRanks.
Import ListNotations.

(** A boundary of rank r contributes r + opens to its left + closes to
    its right. Subtracting the total number of closes recovers its rank
    plus its local domain depth. Zero is reserved for an empty maximum. *)
Record summary:=Summary { opened:nat; closed:nat; peak:nat; failed:bool }.
Definition empty:=Summary 0 0 0 false.
Definition shift x d:=if x=?0 then 0 else x+d.
Definition join a b:=Summary (opened a+opened b) (closed a+closed b)
  (Nat.max (shift (peak a) (closed b)) (shift (peak b) (opened a))) (failed a||failed b).
Definition single e:=match e with down=>Summary 1 0 0 false|up=>Summary 0 1 0 false
  |number None=>Summary 0 0 0 true|number (Some r)=>Summary 0 0 (S r) false end.
Definition finish a:=if failed a then None else Some (peak a-S (closed a)).
Lemma shift_zero x : shift x 0=x.
Proof. destruct x;cbn [shift Nat.eqb];lia. Qed.
Lemma shift_plus x a b : shift (shift x a) b=shift x (a+b).
Proof. destruct x;cbn [shift Nat.eqb Nat.add];lia. Qed.
Lemma shift_max a b d : shift (Nat.max a b) d=Nat.max (shift a d) (shift b d).
Proof. destruct (Nat.le_ge_cases a b) as [L|L];[rewrite Nat.max_r by lia|rewrite Nat.max_l by lia];destruct a,b;cbn [shift Nat.eqb];lia. Qed.
Lemma neutral_l x : join empty x=x.
Proof. destruct x;unfold join,empty;cbn [opened closed failed peak];rewrite shift_zero;reflexivity. Qed.
Lemma neutral_r x : join x empty=x.
Proof. destruct x;unfold join,empty;cbn [opened closed failed peak];rewrite shift_zero,orb_false_r;change (shift 0 opened0) with 0;rewrite Nat.max_0_r,!Nat.add_0_r;reflexivity. Qed.
Lemma join_assoc a b c : join (join a b) c=join a (join b c).
Proof. destruct a,b,c;unfold join;cbn [opened closed peak failed];rewrite !shift_max,!shift_plus,orb_assoc;f_equal;
  try lia;rewrite (Nat.add_comm opened0 closed2),(Nat.add_comm opened0 opened1);lia. Qed.
Definition summarize xs:=fold_right (fun e v=>join (single e) v) empty xs.
Lemma summary_append xs ys:summarize (xs++ys)=join (summarize xs) (summarize ys).
Proof. induction xs;cbn [app summarize fold_right];[now rewrite neutral_l|];unfold summarize in IHxs;now rewrite IHxs,join_assoc. Qed.
Lemma component_summary q : let s:=summarize (events q) in opened s=closed s /\
  match rank_value q with Some r=>failed s=false /\ peak s=S (r+closed s)|None=>failed s=true end.
Proof.
  induction q;[destruct r;cbn [summarize events fold_right];rewrite neutral_r;cbn [rank_value single failed opened closed peak];intuition lia|].
  cbn [events];change (summarize (down :: events q1 ++ up :: events q2)) with (join (single down) (summarize (events q1++up::events q2)));
    rewrite summary_append;change (summarize (up::events q2)) with (join (single up) (summarize (events q2))).
  destruct (summarize (events q1)) as [oa ca pa fa],(summarize (events q2)) as [ob cb pb fb].
  cbn [rank_value opened closed peak failed join single] in *;destruct (rank_value q1) as [u|],(rank_value q2) as [v|];
    repeat match goal with H:_ /\ _ |- _=>destruct H end;subst;cbn [orb shift Nat.add Nat.eqb];
    repeat rewrite ?shift_max,?shift_plus,?shift_zero;cbn [shift Nat.eqb Nat.add];rewrite ?orb_true_r;intuition lia.
Qed.
Theorem finished_rank q : finish (summarize (events q))=rank_value q.
Proof. pose proof (component_summary q) as [B H];unfold finish;destruct (rank_value q);[destruct H as [-> ->];f_equal;lia|now rewrite H]. Qed.

(** Level k contains every interval of 2^k adjacent words. A query
    reads at most one saved entry at each level, preserving list order. *)
Fixpoint block (input:nat->summary) k p:=match k with
  |0=>input p|S j=>join (block input j p) (block input j (p+2^j)) end.
Definition product:=fold_right join empty.
Lemma product_app l r : product (l++r)=join (product l) (product r).
Proof. induction l;[symmetry;apply neutral_l|]. change (join a (product (l++r))=join (join a (product l)) (product r));now rewrite IHl,join_assoc. Qed.
Lemma block_exact input k : forall p,block input k p=product (map input (seq p (2^k))).
Proof.
  induction k;intro p;cbn [block];[cbn;now rewrite neutral_r|];rewrite IHk,IHk,Nat.pow_succ_r';
    replace (2*2^k) with (2^k+2^k) by lia;now rewrite seq_app,map_app,product_app.
Qed.
Fixpoint query input k p n:=match k with 0=>empty|S j=>if 2^j <=? n then
  join (block input j p) (query input j (p+2^j) (n-2^j)) else query input j p n end.
Lemma query_exact input k : forall p n,n<2^k ->query input k p n=product (map input (seq p n)).
Proof.
  induction k;intros p n B;cbn [query];[cbn [Nat.pow] in B;replace n with 0 by lia;reflexivity|].
  rewrite Nat.pow_succ_r' in B;destruct (Nat.leb_spec0 (2^k) n);[|apply IHk;lia].
  rewrite block_exact,IHk by lia;replace n with (2^k+(n-2^k)) at 2 by lia;now rewrite seq_app,map_app,product_app.
Qed.
