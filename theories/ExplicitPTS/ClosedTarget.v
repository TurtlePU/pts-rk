From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Lia.
From PTSrk.PTS Require Import -(notations) Syntax.

(** Prefix trees for the ordinary-term fields in a certificate. Tags
    distinguish rigid global names from local de Bruijn indices. *)
Inductive op := prod_tag | lam_tag | app_tag.
Inductive tree :=
| rank (r : nat) | symbol (i : nat) | index (k : nat)
| node (o : op) (left right : tree).

Definition under (o : op) (k : nat) :=
  match o with app_tag => k | _ => S k end.
Fixpoint size (t : tree) :=
  match t with node _ a b => S (size a + size b) | _ => 1 end.
Fixpoint closed (k : nat) (t : tree) : Prop :=
  match t with
  | index i => i < k
  | node o a b => closed k a /\ closed (under o k) b
  | _ => True end.

Fixpoint lift (j h : nat) (v : tree) :=
  match v with
  | index i => index (if i <? h then i else i+j)
  | node o a b => node o (lift j h a) (lift j (under o h) b)
  | _ => v end.

Fixpoint substitute (k : nat) (v b : tree) :=
  match b with
  | index i => match Nat.compare i k with
      | Lt => index i | Eq => lift k 0 v | Gt => index (pred i) end
  | node o a b => node o (substitute k v a) (substitute (under o k) v b)
  | _ => b end.

Lemma closed_lift v : forall j h, closed (h+j) (lift j h v) <-> closed h v.
Proof.
  induction v; intros j h; simpl; try tauto.
  - destruct (Nat.ltb_spec0 k h); simpl; lia.
  - replace (under o (h+j)) with (under o h + j) by (destruct o; reflexivity).
    rewrite IHv1, IHv2; tauto.
Qed.

Lemma lift_closed v : forall j h, closed h v -> lift j h v = v.
Proof.
  induction v; simpl; intros j h H; auto.
  - apply Nat.ltb_lt in H; now rewrite H.
  - destruct H; f_equal; auto.
Qed.

Fixpoint first (k : nat) (b : tree) : option nat :=
  match b with
  | index i => if i =? k then Some 0 else None
  | node o a b => match first k a with
      | Some p => Some (S p)
      | None => option_map (fun p => S (size a + p)) (first (under o k) b)
      end
  | _ => None end.

Fixpoint subtree (t : tree) (p : nat) : option tree :=
  match p, t with
  | 0,_ => Some t
  | S q,node _ a b => if q <? size a then subtree a q else subtree b (q-size a)
  | _,_ => None end.

Lemma subtree_bound t : forall p v, subtree t p = Some v -> p < size t.
Proof.
  induction t; intros [|p] v; simpl; try discriminate; try lia.
  destruct (Nat.ltb_spec0 p (size t1)); [lia |].
  intros H; apply IHt2 in H; lia.
Qed.

Lemma absent_size b : forall k v, first k b = None -> size (substitute k v b) = size b.
Proof.
  induction b; simpl; intros k0 v H; auto.
  - destruct (k =? k0) eqn:E; try discriminate; apply Nat.eqb_neq in E.
    destruct (k ?= k0) eqn:C; try reflexivity; apply Nat.compare_eq in C; contradiction.
  - destruct (first k0 b1) eqn:E; try discriminate.
    destruct (first (under o k0) b2) eqn:F; try discriminate.
    simpl; rewrite IHb1, IHb2; eauto.
Qed.

Lemma absent_independent b : forall k v w, first k b = None ->
  substitute k v b = substitute k w b.
Proof.
  induction b; simpl; intros k0 v w H; auto.
  - destruct (k =? k0) eqn:E; try discriminate; apply Nat.eqb_neq in E.
    destruct (k ?= k0) eqn:C; try reflexivity; apply Nat.compare_eq in C; contradiction.
  - destruct (first k0 b1) eqn:E; try discriminate.
    destruct (first (under o k0) b2) eqn:F; try discriminate; f_equal; auto.
Qed.

Lemma first_subtree b : forall k v p, first k b = Some p ->
  closed k (substitute k v b) ->
  closed 0 v /\ subtree (substitute k v b) p = Some v.
Proof.
  induction b; simpl; intros k0 v p H C; try discriminate.
  - destruct (k =? k0) eqn:E; try discriminate; apply Nat.eqb_eq in E; subst k.
    rewrite Nat.compare_refl in *; injection H as <-.
    apply (closed_lift v k0 0) in C; rewrite lift_closed by assumption.
    destruct v; simpl; auto.
  - destruct C as [CL CR]; destruct (first k0 b1) as [q|] eqn:E.
    + injection H as <-; destruct (IHb1 _ _ _ E CL) as [V Q].
      pose proof (subtree_bound _ _ _ Q) as L; apply Nat.ltb_lt in L; simpl; rewrite L; auto.
    + destruct (first (under o k0) b2) as [q|] eqn:F; try discriminate.
      injection H as <-; destruct (IHb2 _ _ _ F CR) as [V Q].
      simpl; rewrite (absent_size _ _ _ E).
      assert (L : (size b1 + q <? size b1) = false) by (apply Nat.ltb_ge; lia).
      rewrite L; replace (size b1 + q - size b1) with q by lia; auto.
Qed.

Theorem first_occurrence b T p : first 0 b = Some p -> closed 0 T ->
  forall v, substitute 0 v b = T ->
    closed 0 v /\ subtree T p = Some v /\
    forall w, substitute 0 w b = T -> w = v.
Proof.
  intros F C v E; pose proof C as CV; rewrite <- E in CV.
  destruct (first_subtree _ _ _ _ F CV) as [V Q]; rewrite E in Q; repeat split; auto.
  intros w W; pose proof C as CW; rewrite <- W in CW.
  destruct (first_subtree _ _ _ _ F CW) as [_ R]; rewrite W in R; congruence.
Qed.

Definition op_eq (a b : op) : {a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition tree_eq (a b : tree) : {a=b}+{a<>b}.
Proof. decide equality; auto using Nat.eq_dec, op_eq. Defined.
Fixpoint closed_dec k t : {closed k t}+{~closed k t}.
Proof.
  destruct t; simpl; try (left; trivial; fail).
  - apply lt_dec.
  - destruct (closed_dec k t1), (closed_dec (under o k) t2); tauto.
Defined.

(** Verify an entire pair once. While traversing the body, compare a hole
    by an equality query on the target subtree. The caller can reuse the
    resulting offset for every argument of the same pair. *)
Fixpoint fits (k : nat) (v b T : tree) : bool :=
  match b,T with
  | index i,_ => match Nat.compare i k with
      | Eq => if tree_eq v T then true else false
      | Lt => if tree_eq (index i) T then true else false
      | Gt => if tree_eq (index (pred i)) T then true else false end
  | node o a b, node o' x y => if op_eq o o' then
      (fits k v a x && fits (under o k) v b y)%bool else false
  | rank i,rank j | symbol i,symbol j => i =? j
  | _,_ => false end.

Lemma fits_spec b : forall T k v, closed 0 v ->
  (fits k v b T = true <-> substitute k v b = T).
Proof.
  induction b; intros T j v C; destruct T; cbn [fits substitute];
    try solve [split; discriminate | rewrite Nat.eqb_eq; intuition congruence].
  all: try solve [destruct (k ?= j); rewrite ?(lift_closed v j 0 C);
    repeat match goal with
    | |- context[if tree_eq ?a ?b then _ else _] => destruct (tree_eq a b)
    end; intuition congruence].
  destruct (op_eq o o0); [subst | intuition congruence].
  rewrite Bool.andb_true_iff, IHb1, IHb2 by assumption; intuition congruence.
Qed.

Inductive answer := never | always | required (offset : nat) (value : tree).
Definition accepts (a : answer) v :=
  match a with never => False | always => True | required _ V => v = V end.

Definition classify b T :=
  match first 0 b with
  | None => if fits 0 (rank 0) b T then always else never
  | Some p =>
    match subtree T p with
    | Some V => if closed_dec 0 V then
        if fits 0 V b T then required p V else never else never
    | None => never end end.

Theorem one_test_per_pair b T : closed 0 T ->
  (forall v, accepts (classify b T) v <-> substitute 0 v b = T) /\
  (forall p V, classify b T = required p V ->
    first 0 b = Some p /\ subtree T p = Some V /\ closed 0 V).
Proof.
  intro C; unfold classify; destruct (first 0 b) as [p|] eqn:F.
  - assert (necess : forall v, substitute 0 v b = T -> closed 0 v /\ subtree T p = Some v).
    { intros v E; destruct (first_occurrence _ _ _ F C _ E) as [K [S _]]; auto. }
    destruct (subtree T p) as [V|] eqn:S.
    + destruct (closed_dec 0 V) as [Vclosed|Vopen].
      * destruct (fits 0 V b T) eqn:E.
        -- apply (fits_spec b T _ _ Vclosed) in E; simpl; split.
           ++ intro v; split; [intros ->; assumption | intros K; destruct (necess _ K); congruence].
           ++ intros q w H; injection H as <- <-; auto.
        -- simpl; split; [|discriminate]. intros v; split; [tauto|].
           intros K; destruct (necess _ K) as [_ R]; injection R as <-.
           apply (fits_spec b T _ _ Vclosed) in K; congruence.
      * simpl; split; [|discriminate]. intro v; split; [tauto|].
        intros K; destruct (necess _ K); congruence.
    + simpl; split; [|discriminate]. intro v; split; [tauto|].
      intros K; destruct (necess _ K); congruence.
  - pose proof (fits_spec b T 0 (rank 0) I) as E.
    destruct (fits 0 (rank 0) b T); simpl; split; try discriminate;
      intro v; rewrite (absent_independent _ _ v (rank 0) F); intuition congruence.
Qed.
