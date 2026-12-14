From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PairSchedule.
Import ListNotations.

(** Indexed preorder tokens carry the local binder depth. The token index
    is adjusted only at a variable, including variables inside annotations. *)
Definition cell := (token * nat)%type.
Fixpoint annotate k t : list cell :=
  match t with
  | rank r => [(rank_token r,k)] | symbol i => [(global_token i,k)]
  | index i => [(index_token i,k)]
  | node o a b => (binary_token o,k)::annotate k a ++ annotate (under o k) b end.

Definition lifted j (c : cell) :=
  match c with (index_token i,h) => index_token (if i <? h then i else i+j)
             | (t,_) => t end.

Lemma lifted_prefix v : forall j h, map (lifted j) (annotate h v) = prefix (lift j h v).
Proof.
  induction v; intros j h; simpl; auto.
  rewrite map_app, IHv1, IHv2; reflexivity.
Qed.

Definition instruction (c : cell) : token + nat :=
  match c with
  | (index_token i,k) =>
     match Nat.compare i k with
     | Eq => inr k | Lt => inl (index_token i) | Gt => inl (index_token (pred i)) end
  | (t,_) => inl t end.

Definition expansion (arg : list cell) (c : cell) :=
  match instruction c with inl t => [t] | inr k => map (lifted k) arg end.

Theorem substitution_stream b : forall k v,
  flat_map (expansion (annotate 0 v)) (annotate k b) = prefix (substitute k v b).
Proof.
  induction b; intros j v; cbn [annotate flat_map prefix substitute]; simpl app; auto.
  - unfold expansion, instruction; destruct (k ?= j); simpl; rewrite ?app_nil_r; auto using lifted_prefix.
  - rewrite flat_map_app, IHb1, IHb2; reflexivity.
Qed.

Record cursor := Cursor { body : list cell; offset : nat; copy : list cell }.
Definition remaining arg s :=
  map (lifted (offset s)) (copy s) ++ flat_map (expansion arg) (body s).

(** The argument is shared. Starting a copy sets a cursor to its first
    cell. No shifted or substituted trees are allocated. A list head/tail
    here is one token read or address increment in the annotated arrays. *)
Definition next (arg : list cell) (s : cursor) : option (token * cursor) :=
  match s with Cursor b k (x::xs) => Some (lifted k x, Cursor b k xs)
  | Cursor [] _ [] => None
  | Cursor (x::xs) _ [] =>
    match instruction x with
    | inl t => Some (t,Cursor xs 0 [])
    | inr j => match arg with [] => None | a::rest => Some (lifted j a,Cursor xs j rest) end
    end end.

Lemma next_spec arg s : arg <> [] ->
  match next arg s with
  | None => remaining arg s = []
  | Some (t,s') => remaining arg s = t :: remaining arg s' end.
Proof.
  intro Nonempty; destruct s as [[|b bs] k [|x xs]]; try reflexivity.
  cbn [next]; unfold remaining; simpl; unfold expansion; destruct (instruction b);
    [reflexivity | destruct arg; [contradiction | reflexivity]].
Qed.

(** Count calls to next, including the final exhaustion test. A mismatch
    or premature end of either stream stops the comparison immediately. *)
Fixpoint compare_stream arg s (target : list token) : bool * nat :=
  match next arg s, target with
  | None,[] => (true,1)
  | Some (x,s'),y::ys =>
     if token_eq x y then let '(ok,cost) := compare_stream arg s' ys in (ok,S cost)
     else (false,1)
  | _,_ => (false,1) end.

Theorem stream_bound arg target : forall s, arg <> [] ->
  (fst (compare_stream arg s target) = true <-> remaining arg s = target) /\
  snd (compare_stream arg s target) <= S (length target).
Proof.
  induction target as [|y ys IH]; intros s A; pose proof (next_spec arg s A) as E;
    cbn [compare_stream]; destruct (next arg s) as [[x s']|]; simpl in *; rewrite E;
    try solve [split; [intuition congruence | lia]].
  destruct (token_eq x y) as [->|N]; [|simpl; split; [intuition congruence|lia]].
  specialize (IH s' A); destruct (compare_stream arg s' ys) as [ok count]; simpl in *.
  destruct IH as [K L]; split; [rewrite K; intuition congruence | lia].
Qed.

Theorem inline_comparison b v T :
  let result := compare_stream (annotate 0 v) (Cursor (annotate 0 b) 0 []) (prefix T) in
  (fst result = true <-> substitute 0 v b = T) /\ snd result <= S (size T).
Proof.
  intros result; assert (N : annotate 0 v <> []) by (destruct v; discriminate).
  destruct (stream_bound _ (prefix T) (Cursor (annotate 0 b) 0 []) N) as [E C].
  unfold remaining in E; simpl in E; rewrite substitution_stream in E; rewrite prefix_length in C.
  split; [unfold result; rewrite E; split; [apply prefix_inj | intros ->; reflexivity] | exact C].
Qed.
