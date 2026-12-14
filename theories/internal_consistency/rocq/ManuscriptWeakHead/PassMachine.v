(** Executable P_d in the project's constructor/word model. One tree
    contains the complete tagged subject. A second tree carries the two
    grades at each active lambda, including latent lambdas. Both trees use
    the existing costed de Bruijn substitution at a contraction. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Bounds Runtime.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels DegreePass PassBounds.

Local Abbreviation raw := (Term nat).
Definition tags {n} a b : raw n := app (𝓤 a) (𝓤 b).
Fixpoint full {n} (s : expr n) : raw n :=
  match s with
  | sort i => 𝓤 i
  | variable i => var i
  | product a b A B => Π (app (tags a b) (full A)) (full B)
  | abstraction A t => lam (full A) (full t)
  | application f u => app (full f) (full u)
  end.
Fixpoint labels {n} (t : marked n) : raw n :=
  match t with
  | mvar i => var i
  | msort _ | mpi _ _ _ _ => 𝓤 0
  | mlam a b _ s => lam (tags a b) (labels s)
  | mapp f u => app (labels f) (labels u)
  end.

Lemma full_ren m (s : expr m) : forall n (f : Fin m -> Fin n),
  full (ren f s) = rename f (full s).
Proof. induction s; intros; simpl; rewrite ?IHs, ?IHs1, ?IHs2; reflexivity. Qed.
Lemma labels_ren m (s : marked m) : forall n (f : Fin m -> Fin n),
  labels (mren f s) = rename f (labels s).
Proof. induction s; intros; simpl; rewrite ?IHs, ?IHs1, ?IHs2; reflexivity. Qed.
Lemma full_sub m (s : expr m) : forall n (f : Fin m -> expr n),
  full (sub f s) = replace (fun i => full (f i)) (full s).
Proof.
  induction s; intros; simpl; rewrite ?IHs1, ?IHs2; try reflexivity;
    f_equal; apply replace_ext; intro i; dependent elimination i; first [reflexivity|apply full_ren].
Qed.
Lemma labels_sub m (s : marked m) : forall n (f : Fin m -> marked n),
  labels (msub f s) = replace (fun i => labels (f i)) (labels s).
Proof.
  induction s; intros; simpl; rewrite ?IHs, ?IHs1, ?IHs2; try reflexivity;
    f_equal; apply replace_ext; intro i; dependent elimination i; [reflexivity|apply labels_ren].
Qed.
Lemma full_plug n (s : marked (S n)) u :
  full (subject (plug s u)) = subst (full (subject s)) (full (subject u)).
Proof.
  rewrite subject_plug; unfold single, subst; rewrite full_sub; apply replace_ext;
    intro i; dependent elimination i; reflexivity.
Qed.
Lemma labels_plug n (s : marked (S n)) u :
  labels (plug s u) = subst (labels s) (labels u).
Proof.
  unfold plug, subst; rewrite labels_sub; apply replace_ext; intro i; dependent elimination i; reflexivity.
Qed.

Record execution n := result { data : raw n; marks : raw n; work : nat }.
Arguments result {n}.
Arguments data {n}.
Arguments marks {n}.
Arguments work {n}.

Definition paid {n} charge (x : execution n) := result (data x) (marks x) (charge + work x).
Definition contract_both {n} (s h : raw (S n)) (u v : raw n) :=
  let '(s',c) := Runtime.substCosted s u in
  let '(h',k) := Runtime.substCosted h v in result s' h' (16+c+k).
Definition link {n} d (f h u v : raw n) :=
  let unchanged := result (app f u) (app h v) 16 in
  match f,h with
  | lam _ s, lam (app (𝓤 a) (𝓤 b)) t =>
      if rank a b =? d then contract_both s t u v else unchanged
  | _,_ => unchanged
  end.

Fixpoint execute {n} d (h s : raw n) : execution n :=
  match h,s with
  | lam tag b, lam A t =>
      let o := execute d b t in result (lam A (data o)) (lam tag (marks o)) (8 + work o)
  | app h v, app f u =>
      let l := execute d h f in let r := execute d v u in
      paid (work l + work r) (link d (data l) (marks l) (data r) (marks r))
  | _,_ => result s h 4
  end.

Definition represents {n} (o : execution n) t :=
  data o = full (subject t) /\ marks o = labels t.

Lemma contracted n (s h : raw (S n)) (u v : raw n) :
  data (contract_both s h u v) = subst s u /\ marks (contract_both s h u v) = subst h v.
Proof.
  pose proof (Runtime.substCosted_correct s u); pose proof (Runtime.substCosted_correct h v).
  unfold contract_both; destruct (Runtime.substCosted s u), (Runtime.substCosted h v); simpl in *; auto.
Qed.

Lemma link_correct n d (f u : marked n) :
  represents (link d (full (subject f)) (labels f) (full (subject u)) (labels u)) (finish d f u).
Proof.
  destruct f; try (split; reflexivity).
  unfold represents; cbn [full labels subject tags finish link].
  destruct (rank n0 n1 =? d); [rewrite full_plug, labels_plug; apply contracted|split; reflexivity].
Qed.

Theorem execute_correct n d (t : marked n) :
  represents (execute d (labels t) (full (subject t))) (pass d t).
Proof.
  induction t; try (split; reflexivity).
  - destruct IHt as [D L]; unfold represents in *; cbn [labels subject full execute pass data marks].
    rewrite D,L; auto.
  - destruct IHt1 as [D L], IHt2 as [E K]; unfold represents.
    cbn [labels subject full execute pass paid data marks]; rewrite D,L,E,K; apply link_correct.
Qed.

Lemma full_size n (s : expr n) : Bounds.nodes (full s) <= 5*size s.
Proof.
  induction s; cbn [full tags Bounds.nodes]; unfold size in *;
    cbn [OriginalEndpoint.forget Bounds.nodes]; lia.
Qed.
Lemma label_size n (s : marked n) : Bounds.nodes (labels s) <= 5*mass s.
Proof.
  pose proof (mass_positive _ s); induction s; cbn [labels tags Bounds.nodes] in *;
    rewrite ?mass_lam, ?mass_app in *; try lia.
  - specialize (IHs (mass_positive _ s)); lia.
  - specialize (IHs1 (mass_positive _ s1)); specialize (IHs2 (mass_positive _ s2)); lia.
Qed.

Lemma substitution_work n (s : raw (S n)) (u : raw n) :
  snd (Runtime.substCosted s u) <= 4*(Bounds.nodes s)^2*(Bounds.nodes u)^2.
Proof.
  pose proof (Runtime.substCosted_bound s u) as H; unfold Runtime.liftCharge in H.
  pose proof (Bounds.nodes_positive s); pose proof (Bounds.nodes_positive u).
  cbn [Nat.pow]; nia.
Qed.

(** A single original site is charged for two substitutions, with both
    processed children bounded by the one-pass subject-size estimate. *)
Definition contraction_budget N := 4*(5*2^N)^2*(5*2^N)^2.
Definition local_budget N := 16 + 2*contraction_budget N.
Lemma link_budget n d (f u : marked n) N :
  mass f <= 2^N -> mass u <= 2^N ->
  work (link d (full (subject f)) (labels f) (full (subject u)) (labels u)) <= local_budget N.
Proof.
  intros F U; destruct f as [i|a b A B|i|a b A s|g v];
    cbn [link subject labels full tags work]; unfold local_budget; try lia.
  destruct (rank a b =? d); [|cbn [work]; lia].
  pose proof (substitution_work _ (full (subject s)) (full (subject u))) as D.
  pose proof (substitution_work _ (labels s) (labels u)) as L.
  unfold contract_both; destruct (Runtime.substCosted (full (subject s)) (full (subject u))),
                                 (Runtime.substCosted (labels s) (labels u)); cbn [work snd] in *.
  rewrite mass_lam in F.
  assert (bound : forall x y, x <= 5*2^N -> y <= 5*2^N -> 4*x^2*y^2 <= contraction_budget N).
  { intros; unfold contraction_budget; apply Nat.mul_le_mono;
      [apply Nat.mul_le_mono_l|]; apply Nat.pow_le_mono_l; assumption. }
  assert (P : 4*(Bounds.nodes (full (subject s)))^2*(Bounds.nodes (full (subject u)))^2 <= contraction_budget N).
  { apply bound; eapply Nat.le_trans; [apply full_size|change (5*mass s <= 5*2^N); lia|
                                       apply full_size|change (5*mass u <= 5*2^N); lia]. }
  assert (Q : 4*(Bounds.nodes (labels s))^2*(Bounds.nodes (labels u))^2 <= contraction_budget N).
  { apply bound; eapply Nat.le_trans; [apply label_size|lia|apply label_size|lia]. }
  lia.
Qed.

Definition run_pass {n} d (t : marked n) := execute d (labels t) (full (subject t)).

Lemma visit_budget n d (t : marked n) : forall N, mass t <= N ->
  work (run_pass d t) <= mass t * local_budget N.
Proof.
  induction t as [n i|n a b A B|n i|n a b A s IH|n f IHf u IHu];
    intros N enough; unfold run_pass in *; cbn [labels subject full execute paid work].
  1-3: eapply Nat.le_trans with (m:=1*local_budget N);
    [unfold local_budget; lia|apply Nat.mul_le_mono_r, mass_positive].
  - rewrite mass_lam in *; specialize (IH N ltac:(lia)).
    assert (8 <= local_budget N) by (unfold local_budget; lia); nia.
  - rewrite mass_app in *; specialize (IHf N ltac:(lia)); specialize (IHu N ltac:(lia)).
    destruct (execute_correct _ d f) as [F H], (execute_correct _ d u) as [U V].
    rewrite F,H,U,V.
    assert (exp_f : 2^mass f <= 2^N) by (apply Nat.pow_le_mono_r; lia).
    assert (exp_u : 2^mass u <= 2^N) by (apply Nat.pow_le_mono_r; lia).
    pose proof (link_budget _ d (pass d f) (pass d u) N
      (Nat.le_trans _ _ _ (pass_size _ d f) exp_f)
      (Nat.le_trans _ _ _ (pass_size _ d u) exp_u)).
    nia.
Qed.

Lemma local_exponential N : local_budget N <= 2^(4*N+16).
Proof.
  assert (factor : 5*2^N <= 2^(N+3)) by (rewrite Nat.pow_add_r; cbn [Nat.pow]; lia).
  assert (product : contraction_budget N <= 2^(4*N+14)).
  { unfold contraction_budget. replace (4*N+14) with ((2+(N+3)*2)+(N+3)*2) by lia.
    replace (2^((2+(N+3)*2)+(N+3)*2)) with (2^2 * (2^(N+3))^2 * (2^(N+3))^2)
      by (rewrite <- !Nat.pow_mul_r, <- !Nat.pow_add_r; reflexivity).
    apply Nat.mul_le_mono; [apply Nat.mul_le_mono_l|]; apply Nat.pow_le_mono_l; exact factor. }
  assert (room : 16 <= 2^(4*N+14)) by (change (2^4 <= 2^(4*N+14)); apply Nat.pow_le_mono_r; lia).
  unfold local_budget; replace (4*N+16) with ((4*N+14)+2) by lia.
  rewrite Nat.pow_add_r; cbn [Nat.pow]; lia.
Qed.

Theorem pass_work n d (t : marked n) : work (run_pass d t) <= 2^(21*mass t).
Proof.
  pose proof (visit_budget _ d t _ (Nat.le_refl _)).
  pose proof (Nat.mul_le_mono _ _ _ _ (Runtime.nat_le_exp (mass t)) (local_exponential (mass t))) as B.
  rewrite <- Nat.pow_add_r in B.
  eapply Nat.le_trans; [eapply Nat.le_trans; eassumption|].
  apply Nat.pow_le_mono_r; pose proof (mass_positive _ t); lia.
Qed.

Fixpoint run_rounds {n} r (h s : raw n) : execution n :=
  match r with
  | 0 => result s h 1
  | S k => let o := execute (S k) h s in
           paid (S (work o)) (run_rounds k (marks o) (data o))
  end.
Definition run {n} r (t : marked n) := run_rounds r (labels t) (full (subject t)).

Theorem run_correct n r (t : marked n) : represents (run r t) (rounds r t).
Proof.
  revert t; induction r; intro t; [split; reflexivity|].
  unfold run; cbn [run_rounds rounds]; unfold represents, paid; cbn [marks data].
  destruct (execute_correct _ (S r) t) as [D L]; rewrite D,L; apply IHr.
Qed.

Lemma round_slack N : 1 <= N -> 32*2^N + S (2^(21*N)) <= 2^(32*N).
Proof.
  intro P.
  assert (A : 32*2^N <= 2^(21*N)).
  { change (2^5*2^N <= 2^(21*N)); rewrite <- Nat.pow_add_r; apply Nat.pow_le_mono_r; lia. }
  assert (B : 2^((21*N)+2) <= 2^(32*N)) by (apply Nat.pow_le_mono_r; lia).
  assert (2^(21*N) <> 0) by (apply Nat.pow_nonzero; lia).
  rewrite Nat.pow_add_r in B; cbn [Nat.pow] in B; lia.
Qed.

(** Includes the loop and the work of both substitutions. Passing encodings
    into the engine is explicit. Grade arithmetic uses the project's word
    convention. Working on actual proof trees would incur additional costs. *)
Theorem rounds_work n r (t : marked n) :
  mass (rounds r t) + work (run r t) <= Bounds.tower r (32*mass t).
Proof.
  revert t; induction r; intro t.
  - change (mass t + 1 <= 32*mass t); pose proof (mass_positive _ t); lia.
  - unfold run; cbn [run_rounds paid work rounds].
    destruct (execute_correct _ (S r) t) as [D L]; rewrite L,D.
    fold (run r (pass (S r) t)); fold (run_pass (S r) t).
    rewrite <- (Nat.add_1_r r), Runtime.tower_composition; rewrite Nat.add_1_r.
    specialize (IHr (pass (S r) t)).
    pose proof (Runtime.tower_additive r (32*mass (pass (S r) t)) (S (work (run_pass (S r) t)))) as slack.
    eapply Nat.le_trans; [|eapply Bounds.tower_monotone].
    + eapply Nat.le_trans; [|exact slack]; lia.
    + change (32*mass (pass (S r) t) + S (work (run_pass (S r) t)) <= 2^(32*mass t)).
      eapply Nat.le_trans; [|apply round_slack, mass_positive].
      pose proof (pass_size _ (S r) t); pose proof (pass_work _ (S r) t); lia.
Qed.
