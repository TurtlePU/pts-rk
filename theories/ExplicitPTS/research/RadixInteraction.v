From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS.research Require Import RadixPartition.
Import ListNotations.
Set Implicit Arguments.

(** Each output has two optional roots. The presence bits are tags on its
    return agent, so combining two returns inspects neither subtree. *)
Definition cursor (A : Type) := (list bool * A)%type.
Definition bank A := option (rope (cursor A)).
Definition chunk A := (bank A * bank A)%type.
Definition cat {A} (p q : chunk A) : chunk A :=
  (append (fst p) (fst q), append (snd p) (snd q)).
Definition pack {A} (p : chunk A) : bank A := append (fst p) (snd p).
Definition route_leaf {A} (key : list bool) (x : A) : chunk A :=
  let '(b,v) := pop_bit (key,x) in
  if b then (None, Some (Leaf v)) else (Some (Leaf v), None).

Inductive task (A : Type) :=
| Start (t : bank A)
| Read (key : list bool) (x : A)
| Returned (p : chunk A)
| Parallel (l r : task A)
| Await (left : chunk A) (right : task A).
Arguments Start {A}. Arguments Read {A}. Arguments Returned {A}.
Arguments Parallel {A}. Arguments Await {A}.

Fixpoint tick {A} (t : task A) : task A * nat :=
  match t with
  | Start None => (Returned (None,None),1)
  | Start (Some (Leaf (k,x))) => (Read k x,1)
  | Start (Some (Fork l r)) => (Parallel (Start (Some l)) (Start (Some r)),1)
  | Read k x => (Returned (route_leaf k x),1)
  | Returned p => (Returned p,0)
  | Parallel l r =>
    let '(r',wr) := tick r in
    match l with
    | Returned p => (Await p r',1+wr)
    | _ => let '(l',wl) := tick l in (Parallel l' r',wl+wr)
    end
  | Await p r =>
    match r with
    | Returned q => (Returned (cat p q),1)
    | _ => let '(r',wr) := tick r in (Await p r',wr)
    end
  end.

Definition busy {A} (t : task A) :=
  match t with Returned _ => False | _ => True end.

Inductive finishes {A} : task A -> nat -> nat -> chunk A -> Prop :=
| stop p : finishes (Returned p) 0 0 p
| fired t u d w k p : busy t -> tick t=(u,k) -> finishes u d w p ->
    finishes t (S d) (k+w) p.

Lemma await_busy {A} p (r : task A) : busy r ->
  tick (Await p r) = let '(r',w) := tick r in (Await p r',w).
Proof. destruct r; cbn [busy]; intuition congruence. Qed.

Lemma parallel_busy {A} (l r : task A) : busy l ->
  tick (Parallel l r) = let '(r',wr) := tick r in
    let '(l',wl) := tick l in (Parallel l' r',wl+wr).
Proof. destruct l; cbn [busy]; intuition congruence. Qed.

Lemma await_run {A} p (r : task A) d w q : finishes r d w q ->
  finishes (Await p r) (S d) (w+1) (cat p q).
Proof.
  induction 1.
  - change (finishes (Await p (Returned p0)) 1 (1+0) (cat p p0)).
    eapply fired; [exact I|reflexivity|constructor].
  - replace (k+w+1) with (k+(w+1)) by lia.
    eapply fired; [exact I|rewrite await_busy,H0 by exact H; reflexivity|exact IHfinishes].
Qed.

Lemma parallel_run {A} (l r : task A) dl wl a : finishes l dl wl a ->
  forall dr wr b, finishes r dr wr b ->
  exists d, finishes (Parallel l r) d (wl+wr+2) (cat a b) /\ d<=Nat.max dl dr+2.
Proof.
  intro L; revert r. induction L as [a|l l' dl wl kl a B T L IH]; intros r dr wr b R.
  - destruct R as [b|r r' dr wr kr b Br Tr R].
    + exists 2; split; [|cbn;lia].
      change (finishes (Parallel (Returned a) (Returned b)) 2 (1+(0+1)) (cat a b)).
      eapply fired; [exact I|reflexivity|apply await_run; constructor].
    + exists (S (S dr)); split; [|cbn;lia].
      replace (0+(kr+wr)+2) with ((1+kr)+(wr+1)) by lia.
      eapply fired; [exact I|cbn [tick]; rewrite Tr;reflexivity|now apply await_run].
  - destruct R as [b|r r' dr wr kr b Br Tr R].
    + destruct (IH (Returned b) 0 0 b (stop b)) as [d [D E]].
      exists (S d); split; [|lia].
      replace (kl+wl+0+2) with ((kl+0)+(wl+0+2)) by lia.
      eapply fired; [exact I|rewrite parallel_busy,T by exact B;reflexivity|exact D].
    + destruct (IH r' dr wr b R) as [d [D E]].
      exists (S d); split; [|lia].
      replace (kl+wl+(kr+wr)+2) with ((kl+kr)+(wl+wr+2)) by lia.
      eapply fired; [exact I|rewrite parallel_busy,T,Tr by exact B;reflexivity|exact D].
Qed.

Definition split_bounds {A} (t : bank A) : chunk A :=
  match t with None => (None,None) | Some s => split_map (@pop_bit A) s end.

Theorem split_execution {A} (t : bank A) : exists d w,
  finishes (Start t) d w (split_bounds t) /\
  d <= 3*opt_height t+2 /\ opt_leaves t <= w <= 5*opt_leaves t+1.
Proof.
  destruct t as [t|].
  2:{ exists 1,1;split;[change (@finishes A (Start None) 1 (1+0) (None,None));eapply fired;[exact I|reflexivity|constructor]|cbn;lia]. }
  assert (Go: exists d, finishes (Start (Some t)) d (5*leaves t-3) (split_map (@pop_bit A) t) /\ d<=3*height t+2).
  { induction t as [[k x]|l [dl [L Lt]] r [dr [R Rt]]].
    - exists 2;split;[|cbn;lia].
      change (finishes (Start (Some (Leaf (k,x)))) 2 (1+(1+0)) (route_leaf k x)).
      eapply fired; [exact I|reflexivity|]. eapply fired;[exact I|reflexivity|constructor].
    - destruct (parallel_run L R) as [d [Run D]].
      assert (NZ:forall s:rope(cursor A),0<leaves s) by (intro s; induction s;cbn;lia).
      exists (S d);split;[|cbn [height];lia].
      replace (5*leaves (Fork l r)-3) with (1+((5*leaves l-3)+(5*leaves r-3)+2))
        by (cbn [leaves];specialize (NZ l) as H;specialize (NZ r);lia).
      eapply fired;[exact I|reflexivity|].
      unfold cat in Run; cbn [split_map]; destruct (split_map (@pop_bit A) l);
        destruct (split_map (@pop_bit A) r);exact Run. }
  destruct Go as [d [R H]]. exists d,(5*leaves t-3);split;[exact R|cbn;lia].
Qed.

(** The controller consumes a physically unary number of passes. The
    finishing control has only the remaining counter and its output port. *)
Inductive machine (A:Type) :=
| Loop (passes:nat) (t:bank A)
| Finish (passes:nat) (t:task A)
| Answer (t:bank A).
Arguments Loop {A}. Arguments Finish {A}. Arguments Answer {A}.

Definition pulse {A} (m : machine A) : machine A * nat :=
  match m with
  | Loop O t => (Answer t,1)
  | Loop (S n) t => (Finish n (Start t),1)
  | Finish n (Returned p) => (Loop n (pack p),1)
  | Finish n t => let '(t',w):=tick t in (Finish n t',w)
  | Answer t => (Answer t,0)
  end.

Inductive path {A} : machine A -> nat -> nat -> machine A -> Prop :=
| done m : path m 0 0 m
| next m u r w k v : pulse m=(u,k) -> path u r w v -> path m (S r) (k+w) v.

Lemma finish_busy {A} n (r : task A) : busy r ->
  pulse (Finish n r)=let '(t,w):=tick r in (Finish n t,w).
Proof. destruct r;cbn [busy];intuition congruence. Qed.

Lemma finish_run {A} n (r:task A) d w p : finishes r d w p ->
  path (Finish n r) (S d) (w+1) (Loop n (pack p)).
Proof.
  induction 1.
  - change (path (Finish n (Returned p)) 1 (1+0) (Loop n (pack p))).
    eapply next; [reflexivity|constructor].
  - replace (k+w+1) with (k+(w+1)) by lia.
    eapply next;[rewrite finish_busy,H0 by exact H;reflexivity|exact IHfinishes].
Qed.

Theorem pass_exec {A} n (t:bank A) : exists d w,
  path (Loop (S n) t) d w (Loop n (pass_map (@pop_bit A) t)) /\
  d<=3*opt_height t+4 /\ opt_leaves t <= w <= 5*opt_leaves t+3.
Proof.
  destruct (split_execution t) as [d [w [R [D W]]]].
  exists (S(S d)),(1+(w+1));split;[|lia].
  replace (pass_map (@pop_bit A) t) with (pack(split_bounds t)) by
    (destruct t as [t|];[unfold split_bounds,pack;cbn [pass_map];destruct (split_map (@pop_bit A) t)|];reflexivity).
  eapply next;[reflexivity|apply finish_run,R].
Qed.

Lemma path_link {A} (m u:machine A) d w : path m d w u ->
  forall e v t, path u e v t -> path m (d+e) (w+v) t.
Proof. induction 1; intros e v' t R; cbn; [exact R|rewrite <-Nat.add_assoc;eapply next;eauto]. Qed.

Print Assumptions split_execution.
Print Assumptions pass_exec.
