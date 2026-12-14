(** Written subject nodes, including every inactive field. A trace bounds
    every intermediate subject and counts exactly one per active beta edge. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Bounds Runtime.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels DegreePass OriginalEndpoint.

Definition size {n} (s : expr n) := Bounds.nodes (forget s).
Definition mass {n} (t : marked n) := size (subject t).

Lemma size_positive n (s : expr n) : 1 <= size s.
Proof. apply Bounds.nodes_positive. Qed.
Lemma mass_positive n (s : marked n) : 1 <= mass s.
Proof. apply size_positive. Qed.
Lemma plug_bound n (s : marked (S n)) u : mass (plug s u) <= mass s * mass u.
Proof.
  unfold mass, size; rewrite subject_plug, forget_single; apply Bounds.nodes_subst.
Qed.
Lemma size_app n (f u : expr n) : size (application f u) = S (size f + size u).
Proof. reflexivity. Qed.
Lemma size_lam n (A : expr n) b : size (abstraction A b) = S (size A + size b).
Proof. reflexivity. Qed.
Lemma mass_app n (f u : marked n) : mass (mapp f u) = S (mass f + mass u).
Proof. reflexivity. Qed.
Lemma mass_lam n a b A (s : marked (S n)) : mass (mlam a b A s) = S (size A + mass s).
Proof. reflexivity. Qed.

Inductive trace {n} (bound : nat) (s : expr n) : nat -> expr n -> Type :=
| initial : size s <= bound -> trace bound s 0 s
| advance k t u : trace bound s k t -> position_step t u -> size u <= bound ->
                  trace bound s (S k) u.
Arguments initial {n bound s} _.
Arguments advance {n bound s k t u} _ _ _.

Lemma last_size n B s k (t : expr n) : trace B s k t -> size t <= B.
Proof. destruct 1; assumption. Qed.
Lemma route n B s k (t : expr n) : trace B s k t -> path s t.
Proof. induction 1; eauto using stay, more. Defined.
Lemma enlarge n B C s k (t : expr n) : B <= C -> trace B s k t -> trace C s k t.
Proof. intros cap H; induction H; [apply initial; lia|eapply advance; eauto; lia]. Defined.
Lemma join n B s t k l (u : expr n) :
  trace B s k t -> trace B t l u -> trace B s (l+k) u.
Proof. intros P Q; induction Q; [exact P|eapply advance; eassumption]. Defined.

Lemma under_context n m B (wrap : expr n -> expr m) overhead
  (step : forall s t, position_step s t -> position_step (wrap s) (wrap t))
  (cost : forall s, size (wrap s) = overhead + size s) s k t :
  trace B s k t -> trace (overhead+B) (wrap s) k (wrap t).
Proof.
  intro H; induction H; [apply initial; rewrite cost; lia|].
  eapply advance; [exact IHtrace|apply step; eassumption|rewrite cost; lia].
Defined.

Definition fired {n} d (f : marked n) :=
  match f with mlam a b _ _ => if rank a b =? d then 1 else 0 | _ => 0 end.
Fixpoint steps {n} d (t : marked n) :=
  match t with
  | mlam _ _ _ s => steps d s
  | mapp f u => fired d (pass d f) + (steps d u + steps d f)
  | _ => 0
  end.

Lemma fired_once n d (f : marked n) : fired d f <= 1.
Proof. destruct f; cbn [fired]; try lia. destruct (_ =? _); lia. Qed.
Lemma pass_steps n d (t : marked n) : steps d t <= mass t.
Proof.
  induction t; cbn [steps]; rewrite ?mass_app, ?mass_lam; try lia.
  pose proof (fired_once _ d (pass d t1)); lia.
Qed.

Lemma finish_trace n d (f u : marked n) B :
  S (mass f + mass u) <= B -> mass f * mass u <= B ->
  trace B (application (subject f) (subject u)) (fired d f) (subject (finish d f u)).
Proof.
  intros room copies; destruct f as [i|a b A C|i|a b A s|p q]; cbn [finish fired];
    try (apply initial; exact room).
  destruct (rank a b =? d); [|apply initial; exact room].
  rewrite subject_plug; eapply advance; [apply initial; exact room|apply at_beta|].
  change (size (single (subject s) (subject u)) <= B).
  rewrite <- subject_plug; pose proof (plug_bound _ s u); rewrite mass_lam in copies.
  change (mass (plug s u) <= B); nia.
Defined.

Theorem pass_trace n d (t : marked n) :
  trace (2^mass t) (subject t) (steps d t) (subject (pass d t)).
Proof.
  induction t as [n i|n a b A C|n i|n a b A s IH|n f F u U];
    cbn [steps subject pass].
  1-3: apply initial; apply Runtime.nat_le_exp.
  - pose (p := under_context _ _ _ (abstraction A) (S (size A)) (at_body A)
                 (fun _ => eq_refl) _ _ _ IH).
    eapply enlarge; [|exact p]. rewrite mass_lam.
    pose proof (Runtime.nat_le_exp (size A)).
    pose proof (Bounds.exponential_join _ _ (size_positive _ A) (mass_positive _ s)); lia.
  - pose (p := under_context _ _ _ (fun h => application h (subject u)) (S (mass u))
                 (fun i j h => at_function i j (subject u) h)
                 ltac:(intro i; change (S (size i + size (subject u)) = S (size (subject u)) + size i); lia) _ _ _ F).
    pose (q := under_context _ _ _ (application (subject (pass d f))) (S (mass (pass d f)))
                 (at_argument (subject (pass d f))) (fun _ => eq_refl) _ _ _ U).
    pose proof (last_size _ _ _ _ _ F) as f'; change (mass (pass d f) <= 2^mass f) in f'.
    pose proof (last_size _ _ _ _ _ U) as u'; change (mass (pass d u) <= 2^mass u) in u'.
    pose proof (Bounds.exponential_join _ _ (mass_positive _ f) (mass_positive _ u)) as room.
    pose proof (Runtime.nat_le_exp (mass u)) as arg.
    rewrite mass_app. eapply join; [eapply join; [eapply enlarge; [|exact p]|eapply enlarge; [|exact q]]|].
    + lia.
    + lia.
    + apply finish_trace; [lia|]. rewrite Nat.pow_succ_r', Nat.pow_add_r.
      pose proof (Nat.mul_le_mono _ _ _ _ f' u'); lia.
Defined.

Lemma pass_size n d (t : marked n) : mass (pass d t) <= 2^mass t.
Proof. exact (last_size _ _ _ _ _ (pass_trace _ d t)). Qed.

Fixpoint count {n} r (t : marked n) :=
  match r with 0 => 0 | S k => count k (pass (S k) t) + steps (S k) t end.

Theorem rounds_trace n r (t : marked n) :
  trace (Bounds.tower r (mass t)) (subject t) (count r t) (subject (rounds r t)).
Proof.
  revert t; induction r; intro t; cbn [rounds count].
  - apply initial; reflexivity.
  - replace (S r) with (r+1) at 1 by lia; rewrite Runtime.tower_composition.
    change (trace (Bounds.tower r (2^mass t)) (subject t) (count r (pass (S r) t) + steps (S r) t) (subject (rounds r (pass (S r) t)))).
    eapply join.
    + eapply enlarge; [|apply pass_trace]. apply (Runtime.tower_height_monotone 0 r); lia.
    + eapply enlarge; [|apply IHr]. apply Bounds.tower_monotone, pass_size.
Defined.

Lemma count_bound n r (t : marked n) : count r t <= Bounds.tower r (2*mass t+1).
Proof.
  revert t; induction r; intro t; cbn [count]; [cbn; lia|].
  rewrite <- (Nat.add_1_r r), Runtime.tower_composition; rewrite Nat.add_1_r.
  specialize (IHr (pass (S r) t)).
  pose proof (pass_steps _ (S r) t); pose proof (pass_size _ (S r) t).
  eapply Nat.le_trans; [apply Nat.add_le_mono; [exact IHr|eassumption]|].
  eapply Nat.le_trans; [apply Runtime.tower_additive|apply Bounds.tower_monotone].
  change (2*mass (pass (S r) t)+1+mass t <= 2^(2*mass t+1)).
  rewrite Nat.pow_add_r. replace (2*mass t) with (mass t + mass t) by lia; rewrite Nat.pow_add_r.
  pose proof (Runtime.nat_le_exp (mass t)); pose proof (mass_positive _ t).
  assert (2 <= 2^mass t) by (change (2^1 <= 2^mass t); apply Nat.pow_le_mono_r; lia).
  cbn [Nat.pow]; nia.
Qed.
