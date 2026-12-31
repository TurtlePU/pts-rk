From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
Import ListNotations.
Set Implicit Arguments.

(** One bit plane for last-value propagation through a sorted list of
    writes and requests. [None] denotes a request. The upward traversal
    stores the last write of the left child on each fork. *)
Definition tag := option bool.
Definition newer (old recent:tag) := match recent with Some _=>recent | None=>old end.
Inductive bank : Set := Lane (x:tag) | Fork (left_last:tag) (l r:bank).
Fixpoint leaves t := match t with Lane _=>1 | Fork _ l r=>leaves l+leaves r end.
Fixpoint height t := match t with Lane _=>0 | Fork _ l r=>S(Nat.max (height l) (height r)) end.
Fixpoint seq_of t := match t with Lane x=>[x] | Fork _ l r=>seq_of l++seq_of r end.
Inductive mode := Up | Down (initial:tag).
Definition left_mode (m:mode) := m.
Definition right_mode (m:mode) (s:tag) := match m with Up=>Up | Down x=>Down (newer x s) end.
Definition hit (m:mode) x := match m with Up=>x | Down p=>newer p x end.
Definition result := (tag*bank)%type.
Definition join (p q:result) : result :=
  (newer (fst p) (fst q), Fork (fst p) (snd p) (snd q)).
Fixpoint traverse m t : result :=
  match t with
  | Lane x=>let y:=hit m x in (y,Lane y)
  | Fork s l r=>join (traverse (left_mode m) l) (traverse (right_mode m s) r)
  end.

Fixpoint scan_list (p:tag) (xs:list tag) :=
  match xs with []=>[] | x::tl=>let y:=newer p x in y::scan_list y tl end.
Definition summary (xs:list tag) := fold_left newer xs None.
Lemma newer_assoc x y z : newer (newer x y) z=newer x (newer y z).
Proof. destruct y,z;reflexivity. Qed.
Lemma accumulator xs : forall p,fold_left newer xs p = newer p (summary xs).
Proof.
  unfold summary. induction xs as [|x xs IH];intro p;[reflexivity|].
  cbn [fold_left];rewrite (IH (newer p x)),(IH (newer None x)).
  rewrite newer_assoc;destruct x;reflexivity.
Qed.
Lemma summary_app xs ys : summary (xs++ys)=newer (summary xs) (summary ys).
Proof. unfold summary at 1;rewrite fold_left_app;apply accumulator. Qed.
Lemma scan_app xs ys : forall p,scan_list p (xs++ys)=scan_list p xs++scan_list (newer p (summary xs)) ys.
Proof.
  intro p;rewrite <-accumulator;revert p;induction xs;intro p;cbn;[reflexivity|now rewrite IHxs].
Qed.
Lemma up_summary t : fst (traverse Up t)=summary(seq_of t).
Proof. induction t;[destruct x;reflexivity|];change (newer (fst (traverse Up t1)) (fst (traverse Up t2))=summary(seq_of t1++seq_of t2));now rewrite summary_app,IHt1,IHt2. Qed.
Theorem scan_contents t p :
  seq_of(snd(traverse (Down p) (snd(traverse Up t))))=scan_list p (seq_of t).
Proof.
  revert p;induction t;intro p;[reflexivity|].
  change (seq_of(snd(traverse (Down p) (snd(traverse Up t1)))) ++
    seq_of(snd(traverse (Down(newer p (fst(traverse Up t1)))) (snd(traverse Up t2)))) =
    scan_list p (seq_of t1++seq_of t2)).
  rewrite IHt1,IHt2,scan_app,up_summary;reflexivity.
Qed.
Lemma shape t : forall m, leaves (snd(traverse m t))=leaves t /\ height(snd(traverse m t))=height t.
Proof. induction t;intro m;[split;reflexivity|];cbn [traverse join snd leaves height];destruct (IHt1 (left_mode m)),(IHt2 (right_mode m left_last));congruence || (split;congruence). Qed.

Inductive task := Visit (m:mode) (t:bank) | Returned (x:result)
 | Parallel (l r:task) | Await (x:result) (r:task).
Definition busy t := match t with Returned _=>False | _=>True end.
Fixpoint tick (t:task) : task*nat :=
  match t with
  | Visit m (Lane x) => (Returned (hit m x,Lane (hit m x)),1)
  | Visit m (Fork s l r) => (Parallel (Visit (left_mode m) l) (Visit (right_mode m s) r),1)
  | Returned x => (t,0)
  | Parallel l r => let '(v,j):=tick r in match l with
      | Returned x=>(Await x v,1+j) | _=>let '(u,i):=tick l in (Parallel u v,i+j) end
  | Await x r => match r with Returned y=>(Returned (join x y),1)
      | _=>let '(v,j):=tick r in (Await x v,j) end end.

Inductive finishes : task -> nat -> nat -> result -> Prop :=
| stop x : finishes (Returned x) 0 0 x
| fired t u d w k x : busy t -> tick t=(u,k) -> finishes u d w x -> finishes t (S d) (k+w) x.

Lemma await_busy p r : busy r ->
  tick (Await p r) = let '(r',w) := tick r in (Await p r',w).
Proof. destruct r;cbn [busy];intuition congruence. Qed.
Lemma parallel_busy l r : busy l ->
  tick (Parallel l r) = let '(r',wr) := tick r in let '(l',wl) := tick l in (Parallel l' r',wl+wr).
Proof. destruct l;cbn [busy];intuition congruence. Qed.
Lemma await_run p r d w q : finishes r d w q -> finishes (Await p r) (S d) (w+1) (join p q).
Proof.
  induction 1.
  - change (finishes (Await p (Returned x)) 1 (1+0) (join p x)). eapply fired;[exact I|reflexivity|constructor].
  - replace (k+w+1) with (k+(w+1)) by lia.
    eapply fired;[exact I|rewrite await_busy,H0 by exact H;reflexivity|exact IHfinishes].
Qed.
Lemma parallel_run l r dl wl a : finishes l dl wl a ->
  forall dr wr b, finishes r dr wr b ->
  exists d, finishes (Parallel l r) d (wl+wr+2) (join a b) /\ d<=Nat.max dl dr+2.
Proof.
  intro L;revert r;induction L as [a|l l' dl wl kl a B T L IH];intros r dr wr b R.
  - destruct R as [b|r r' dr wr kr b Br Tr R].
    + exists 2;split;[|cbn;lia]. change (finishes (Parallel (Returned a) (Returned b)) 2 (1+(0+1)) (join a b)).
      eapply fired;[exact I|reflexivity|apply await_run;constructor].
    + exists (S (S dr));split;[|cbn;lia]. replace (0+(kr+wr)+2) with ((1+kr)+(wr+1)) by lia.
      eapply fired;[exact I|cbn [tick];rewrite Tr;reflexivity|now apply await_run].
  - destruct R as [b|r r' dr wr kr b Br Tr R].
    + destruct (IH (Returned b) 0 0 b (stop b)) as [d [D E]]. exists (S d);split;[|lia].
      replace (kl+wl+0+2) with ((kl+0)+(wl+0+2)) by lia.
      eapply fired;[exact I|rewrite parallel_busy,T by exact B;reflexivity|exact D].
    + destruct (IH r' dr wr b R) as [d [D E]]. exists (S d);split;[|lia].
      replace (kl+wl+(kr+wr)+2) with ((kl+kr)+(wl+wr+2)) by lia.
      eapply fired;[exact I|rewrite parallel_busy,T,Tr by exact B;reflexivity|exact D].
Qed.
Lemma traverse_run t : forall m, exists d w,
  finishes (Visit m t) d w (traverse m t) /\ d<=3*height t+1 /\ w+3=4*leaves t.
Proof.
  induction t as [x|s l L r R];intro m.
  - exists 1,1;split;[change(finishes (Visit m (Lane x)) 1 (1+0) (traverse m (Lane x)));eapply fired;[exact I|reflexivity|constructor]|cbn;lia].
  - destruct (L (left_mode m)) as [dl [wl [Lt [Dl Wl]]]],(R (right_mode m s)) as [dr [wr [Rt [Dr Wr]]]].
    destruct (parallel_run Lt Rt) as [d [Run D]]. exists (S d),(1+(wl+wr+2));split.
    + eapply fired;[exact I|reflexivity|exact Run].
    + cbn [height leaves];lia.
Qed.
Print Assumptions scan_contents.
Print Assumptions traverse_run.
