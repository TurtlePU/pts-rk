From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PairSchedule.
Import ListNotations.

(** Each job contains a tag, at most two pointers and two words. Binary
    trees live in read-only memory. The traversal stack holds pending
    siblings. A hole opens the argument at its root in the same step. *)
Inductive job := unshifted (t : tree) | shifted (amount depth : nat) (t : tree)
  | replacing (arg : tree) (depth : nat) (t : tree).
Definition interpretation j := match j with unshifted t => t | shifted d h t => lift d h t
  | replacing v h t => substitute h v t end.
Definition contents (s : list job) := flat_map (fun j => prefix (interpretation j)) s.

Definition read_shift d h t (s : list job) := match t with
  | rank i => (rank_token i,s) | symbol i => (global_token i,s)
  | index i => (index_token (if i <? h then i else i+d),s)
  | node o a b => (binary_token o, shifted d h a :: shifted d (under o h) b :: s) end.
Definition read_job j (s : list job) := match j with
  | unshifted t => match t with
    | rank i => (rank_token i,s) | symbol i => (global_token i,s) | index i => (index_token i,s)
    | node o a b => (binary_token o, unshifted a :: unshifted b :: s) end
  | shifted d h t => read_shift d h t s
  | replacing v h t => match t with
    | rank i => (rank_token i,s) | symbol i => (global_token i,s)
    | index i => match Nat.compare i h with Eq => read_shift h 0 v s
      | Lt => (index_token i,s) | Gt => (index_token (pred i),s) end
    | node o a b => (binary_token o, replacing v h a :: replacing v (under o h) b :: s) end end.

Lemma read_shift_exact d h t s : let '(a,r) := read_shift d h t s in
  a :: contents r = prefix (lift d h t) ++ contents s /\ length r <= 2 + length s.
Proof. destruct t; simpl; unfold contents; simpl; rewrite ?app_assoc; auto. Qed.
Lemma read_job_exact j s : let '(a,r) := read_job j s in
  a :: contents r = contents (j::s) /\ length r <= 2 + length s.
Proof.
  destruct j as [t|d h t|v h t]; [destruct t|apply read_shift_exact|destruct t];
    simpl; unfold contents; simpl; rewrite ?app_assoc; try tauto; auto.
  destruct (k ?= h); auto; apply read_shift_exact.
Qed.

Definition take (s : list job) token := match s with [] => None | j::rest =>
  let '(a,r) := read_job j rest in if token_eq a token then Some r else None end.
Definition root_token t := match t with rank i => rank_token i | symbol i => global_token i
  | index i => index_token i | node o _ _ => binary_token o end.
(** The demanded tree supplies the recursion measure. Both rejection and
    success visit at most its number of vertices. The second projection
    counts calls to take. *)
Fixpoint consume (target : tree) (s : list job) : option (list job) * nat :=
  match take s (root_token target) with
  | None => (None,1)
  | Some r => match target with node _ a b => let '(leftover,k) := consume a r in
      match leftover with None => (None,S k) | Some rest =>
        let '(out,j) := consume b rest in (out,S (k+j)) end
    | _ => (Some r,1) end end.
Lemma take_exact s t :
  (forall r, take s t = Some r -> contents s = t :: contents r /\ length r <= S (length s)) /\
  (take s t = None -> forall xs, contents s <> t::xs).
Proof.
  destruct s as [|j s]; simpl; [split; discriminate|].
  pose proof (read_job_exact j s) as K; destruct (read_job j s) as [a r]; destruct K as [K L].
  unfold take; destruct (token_eq a t) as [->|N]; split; try discriminate.
  - intros z H; injection H as <-; auto.
  - intros _ xs E; change (contents (j::s) = t::xs) in E; rewrite E in K; congruence.
Qed.
Lemma consume_exact t : forall s, let '(res,c) := consume t s in c <= size t /\
  match res with Some r => contents s = prefix t ++ contents r /\ length r <= length s + c
  | None => forall xs, contents s <> prefix t ++ xs end.
Proof.
  induction t as [i|i|i|o a IH b J]; intro s; cbn [consume];
    destruct (take s _) as [r|] eqn:E.
  all: try solve [split; [simpl;lia|intros xs H; eapply (proj2 (take_exact _ _) E); exact H]].
  all: destruct (proj1 (take_exact _ _) _ E) as [EQ SZ]; try solve [simpl; intuition lia].
  specialize (IH r); destruct (consume a r) as [[p|] k]; destruct IH as [K V].
  - destruct V as [U L]; specialize (J p); destruct (consume b p) as [[z|] q]; destruct J as [Q W].
    + destruct W as [V M]; simpl; split; [lia|split; [rewrite EQ,U,V,app_assoc; reflexivity|lia]].
    + split; [simpl;lia|intros xs X; rewrite EQ,U in X; simpl in X; injection X as X;
        rewrite <- app_assoc in X; apply app_inv_head in X; exact (W xs X)].
  - split; [simpl;lia|intros xs X; rewrite EQ in X; simpl in X; injection X as X;
      rewrite <- app_assoc in X; exact (V _ X)].
Qed.

Definition compare_jobs (s : list job) target :=
  let '(r,k) := consume target s in
  (match r with Some [] => true | _ => false end,k).
Lemma nonempty_job j : prefix (interpretation j) <> [].
Proof. destruct (interpretation j); discriminate. Qed.
Lemma contents_empty s : contents s = [] -> s = [].
Proof. destruct s; simpl; auto; intro H; apply app_eq_nil in H as [H _]; apply nonempty_job in H; contradiction. Qed.
Theorem comparison s target : (fst (compare_jobs s target) = true <-> contents s = prefix target) /\
  snd (compare_jobs s target) <= size target.
Proof.
  pose proof (consume_exact target s); unfold compare_jobs; destruct (consume target s) as [[r|] k];
    simpl; destruct H as [K V]; split; auto.
  - destruct V as [E _]; rewrite E; split.
    + destruct r; [rewrite app_nil_r|discriminate]; reflexivity.
    + intro H; rewrite <- (app_nil_r (prefix target)) in H at 2; apply app_inv_head, contents_empty in H; now subst.
  - split; [discriminate|intro H; specialize (V []); rewrite app_nil_r in V; contradiction].
Qed.

(** Per successful step the stack grows by at most one. This includes
    intermediate stacks on failed comparisons that return no final stack. *)
Inductive reachable : nat -> list job -> list job -> Prop :=
| zero s : reachable 0 s s
| more k s p t u : reachable k s p -> take p t = Some u -> reachable (S k) s u.
Lemma stack_bound k s p : reachable k s p -> length p <= length s + k.
Proof. intro H; induction H; [lia|destruct (proj1 (take_exact _ _) _ H0); lia]. Qed.
