(** Bounded arithmetic tableaux for the variable natural fields in the
    frozen version-one format.  The tableau follows the actual positive
    constructors, whose payload is LSB-first with continuation bits. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics TraceFormulas EAProofSyntaxV1.
Import ListNotations.
Set Implicit Arguments.
Open Scope N_scope.

Fixpoint eap_small (n : nat) : term :=
  match n with O => zero | S k => succ (eap_small k) end.
Lemma eap_small_denote rho n : term_denote rho (eap_small n) = N.of_nat n.
Proof. induction n; cbn [eap_small term_denote succ zero arithmetic_fn1];
  [reflexivity | now rewrite IHn, Nat2N.inj_succ]. Qed.
Lemma eap_small_language n : term_wf TEA (eap_small n) = true.
Proof. induction n; cbn; auto. Qed.
Lemma eap_small_scoped k n : scoped_term k (eap_small n) = true.
Proof. induction n; cbn; auto. Qed.

Definition eap_pos_step_formula (n c m d : term) : formula :=
  And (le one m)
    (Or (And (Eq n (add m m)) (eap_concat_formula (eap_small 6) d c))
        (And (Eq n (succ (add m m))) (eap_concat_formula (eap_small 7) d c))).

Definition eap_lift4 t := ren_term S (ren_term S (ren_term S (ren_term S t))).

Definition eap_pos_trace_edge (A C w B i : term) : formula :=
  bounded_exists B (bounded_exists (ren_term S B)
    (bounded_exists (ren_term S (ren_term S B))
      (bounded_exists (ren_term S (ren_term S (ren_term S B)))
        (And (field_formula (eap_lift4 A) (eap_lift4 w) (eap_lift4 i) (Var 3))
          (And (field_formula (eap_lift4 C) (eap_lift4 w) (eap_lift4 i) (Var 2))
            (And (field_formula (eap_lift4 A) (eap_lift4 w) (succ (eap_lift4 i)) (Var 1))
              (And (field_formula (eap_lift4 C) (eap_lift4 w) (succ (eap_lift4 i)) (Var 0))
                (eap_pos_step_formula (Var 3) (Var 2) (Var 1) (Var 0))))))))).

Definition eap_pos_trace_formula (A C w B k n c : term) : formula :=
  And (field_formula A w zero n)
    (And (field_formula C w zero c)
      (And (field_formula A w k one)
        (And (field_formula C w k (succ one))
          (bounded_forall k
            (Imp (le (succ (Var 0)) (ren_term S k))
              (eap_pos_trace_edge (ren_term S A) (ren_term S C)
                (ren_term S w) (ren_term S B) (Var 0))))))).

Definition eap_pos_width n c := succ (add n c).
Definition eap_pos_capacity n c := exp2 (mul (eap_pos_width n c) (succ n)).

(** There are at most n transitions.  Each of the two arrays uses the
    fixed width n+c+1 and has at most n+1 entries.  This generous elementary
    bound is a bound on auxiliary witnesses, not a restriction on packets. *)
Definition eap_pos_bits_formula (n c : term) : formula :=
  bounded_exists n
    (bounded_exists (ren_term S (eap_pos_capacity n c))
      (bounded_exists (ren_term S (ren_term S (eap_pos_capacity n c)))
        (eap_pos_trace_formula (Var 1) (Var 0)
          (ren_term S (ren_term S (ren_term S (eap_pos_width n c))))
          (ren_term S (ren_term S (ren_term S (add n c)))) (Var 2)
          (ren_term S (ren_term S (ren_term S n)))
          (ren_term S (ren_term S (ren_term S c)))))).

Definition eap_atom_formula (n c : term) : formula :=
  Or (And (Eq n zero) (Eq c (eap_small 4)))
    (bounded_exists c
      (And (eap_pos_bits_formula (ren_term S n) (Var 0))
        (eap_concat_formula (eap_small 5) (Var 0) (ren_term S c)))).

Local Ltac eap_bound := repeat first
  [apply arithmetic_bounded_and | apply bounded_exists_bounded
  | apply bounded_forall_bounded | apply eap_concat_bounded
  | apply field_formula_bounded | apply B_Not | apply B_Imp
  | apply B_Eq | apply B_Rel2].

Lemma eap_pos_step_bounded n c m d : bounded (eap_pos_step_formula n c m d).
Proof. unfold eap_pos_step_formula, Or. eap_bound. Qed.
Lemma eap_pos_trace_edge_bounded A C w B i : bounded (eap_pos_trace_edge A C w B i).
Proof. unfold eap_pos_trace_edge. eap_bound. Qed.
Lemma eap_pos_trace_bounded A C w B k n c : bounded (eap_pos_trace_formula A C w B k n c).
Proof. unfold eap_pos_trace_formula. eap_bound. Qed.
Lemma eap_pos_bits_bounded n c : bounded (eap_pos_bits_formula n c).
Proof. unfold eap_pos_bits_formula. eap_bound. Qed.
Lemma eap_atom_bounded n c : bounded (eap_atom_formula n c).
Proof. unfold eap_atom_formula, Or. eap_bound. Qed.

Lemma eap_pos_step_language n c m d :
  term_wf TEA n = true -> term_wf TEA c = true ->
  term_wf TEA m = true -> term_wf TEA d = true ->
  formula_wf TEA (eap_pos_step_formula n c m d) = true.
Proof.
  intros Hn Hc Hm Hd. unfold eap_pos_step_formula, And, Or, le, one, zero, add, succ.
  cbn [formula_wf term_wf fn0_ok fn1_ok fn2_ok rel2_ok Nat.eqb Nat.leb].
  rewrite !eap_concat_language by (auto; apply eap_small_language).
  now rewrite Hn, Hm.
Qed.

Lemma eap_pos_trace_edge_language A C w B i :
  term_wf TEA A = true -> term_wf TEA C = true ->
  term_wf TEA w = true -> term_wf TEA B = true -> term_wf TEA i = true ->
  formula_wf TEA (eap_pos_trace_edge A C w B i) = true.
Proof.
  intros HA HC Hw HB Hi. unfold eap_pos_trace_edge.
  repeat (apply bounded_exists_language; [now repeat rewrite term_wf_ren |]).
  unfold And; cbn [formula_wf].
  repeat rewrite field_formula_language by
    (unfold eap_lift4, succ; cbn; repeat rewrite term_wf_ren; auto).
  rewrite eap_pos_step_language by reflexivity. reflexivity.
Qed.

Lemma eap_pos_trace_language A C w B k n c :
  term_wf TEA A = true -> term_wf TEA C = true ->
  term_wf TEA w = true -> term_wf TEA B = true ->
  term_wf TEA k = true -> term_wf TEA n = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_pos_trace_formula A C w B k n c) = true.
Proof.
  intros HA HC Hw HB Hk Hn Hc. unfold eap_pos_trace_formula, And; cbn [formula_wf].
  repeat rewrite field_formula_language by (auto; reflexivity).
  rewrite bounded_forall_language; [reflexivity | exact Hk |].
  cbn [formula_wf]. rewrite eap_pos_trace_edge_language by
    (rewrite ?term_wf_ren; auto).
  unfold le, succ; cbn. now rewrite term_wf_ren, Hk.
Qed.

Lemma eap_pos_bits_language n c :
  term_wf TEA n = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_pos_bits_formula n c) = true.
Proof.
  intros Hn Hc. unfold eap_pos_bits_formula.
  apply bounded_exists_language; [exact Hn |].
  repeat (apply bounded_exists_language; [unfold eap_pos_capacity, eap_pos_width,
    exp2, mul, succ, add; rewrite ?term_wf_ren; cbn; now rewrite Hn, Hc |]).
  apply eap_pos_trace_language; try reflexivity; repeat rewrite term_wf_ren;
    unfold eap_pos_width, succ, add; cbn; now rewrite ?Hn, ?Hc.
Qed.

Lemma eap_atom_language n c : term_wf TEA n = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_atom_formula n c) = true.
Proof.
  intros Hn Hc. unfold eap_atom_formula, Or, And; cbn [formula_wf].
  rewrite bounded_exists_language; [|exact Hc|].
  - cbn. rewrite Hn, Hc. reflexivity.
  - cbn [formula_wf]. rewrite eap_pos_bits_language by (rewrite ?term_wf_ren; auto).
    rewrite eap_concat_language by (rewrite ?term_wf_ren; auto; apply eap_small_language).
    reflexivity.
Qed.

Definition eap_pos_step (n c m d : N) : Prop :=
  1 <= m /\
  ((n = 2 * m /\ c = word_code ([true; false] ++ code_bits
    (match d with N0 => xH | Npos p => p end)) /\ d <> 0) \/
   (n = 2 * m + 1 /\ c = word_code ([true; true] ++ code_bits
    (match d with N0 => xH | Npos p => p end)) /\ d <> 0)).

Lemma eap_word_of_positive d : d <> 0 ->
  word_code (code_bits (match d with N0 => xH | Npos p => p end)) = d.
Proof. destruct d; [contradiction |]. intro H. unfold word_code.
  now rewrite bits_code_code_bits. Qed.

Lemma eap_concat_nonzero_right rho a b c :
  formula_denote rho (eap_concat_formula a b c) -> term_denote rho b <> 0.
Proof.
  rewrite eap_concat_denote. intros [n [_ [_ [H _]]]] E.
  pose proof (N.pow_nonzero 2 n ltac:(discriminate)). lia.
Qed.

Lemma eap_disjunction_denote rho p q : decidable (formula_denote rho p) ->
  (formula_denote rho (Or p q) <-> formula_denote rho p \/ formula_denote rho q).
Proof. unfold Or. cbn. intros [HP|HP]; tauto. Qed.

Lemma eap_pos_step_denote rho n c m d :
  formula_denote rho (eap_pos_step_formula n c m d) <->
  eap_pos_step (term_denote rho n) (term_denote rho c)
    (term_denote rho m) (term_denote rho d).
Proof.
  unfold eap_pos_step_formula.
  rewrite conjunction_denote by (apply bounded_formula_denote_dec; eap_bound).
  rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec; eap_bound).
  rewrite !conjunction_denote by (apply bounded_formula_denote_dec; eap_bound).
  assert (HC6 : formula_denote rho (eap_concat_formula (eap_small 6) d c) <->
    term_denote rho c = word_code ([true; false] ++ code_bits
      (match term_denote rho d with N0 => xH | Npos p => p end)) /\ term_denote rho d <> 0).
  { split.
    - intro H. pose proof (eap_concat_nonzero_right H) as Hd.
      rewrite (@eap_concat_words rho (eap_small 6) d c [true; false] _ ltac:(reflexivity)
        (eq_sym (eap_word_of_positive Hd))) in H. auto.
    - intros [H Hd]. rewrite (@eap_concat_words rho (eap_small 6) d c [true; false] _ ltac:(reflexivity)
        (eq_sym (eap_word_of_positive Hd))). exact H. }
  assert (HC7 : formula_denote rho (eap_concat_formula (eap_small 7) d c) <->
    term_denote rho c = word_code ([true; true] ++ code_bits
      (match term_denote rho d with N0 => xH | Npos p => p end)) /\ term_denote rho d <> 0).
  { split.
    - intro H. pose proof (eap_concat_nonzero_right H) as Hd.
      rewrite (@eap_concat_words rho (eap_small 7) d c [true; true] _ ltac:(reflexivity)
        (eq_sym (eap_word_of_positive Hd))) in H. auto.
    - intros [H Hd]. rewrite (@eap_concat_words rho (eap_small 7) d c [true; true] _ ltac:(reflexivity)
        (eq_sym (eap_word_of_positive Hd))). exact H. }
  rewrite HC6, HC7. unfold eap_pos_step.
  cbn [formula_denote term_denote le one zero succ add arithmetic_fn1 arithmetic_fn2 Nat.eqb].
  intuition lia.
Qed.

Print Assumptions eap_pos_step_denote.
Local Opaque eap_pos_step_formula.
Local Ltac eap_bound_more := repeat first
  [apply eap_pos_step_bounded | apply arithmetic_bounded_and | apply bounded_exists_bounded
  | apply bounded_forall_bounded | apply eap_concat_bounded
  | apply field_formula_bounded | apply B_Not | apply B_Imp | apply B_Eq | apply B_Rel2].

Definition eap_pos_edge (A C : N) (w : nat) (B : N) (i : nat) : Prop :=
  exists n c m d,
    n <= B /\ c <= B /\ m <= B /\ d <= B /\
    n = field_at w A i /\ c = field_at w C i /\
    m = field_at w A (S i) /\ d = field_at w C (S i) /\
    eap_pos_step n c m d.

Lemma eap_pos_trace_edge_denote rho A C w B i :
  formula_denote rho (eap_pos_trace_edge A C w B i) <->
  eap_pos_edge (term_denote rho A) (term_denote rho C)
    (N.to_nat (term_denote rho w)) (term_denote rho B) (N.to_nat (term_denote rho i)).
Proof.
  unfold eap_pos_trace_edge.
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec; eap_bound_more).
  setoid_rewrite bounded_exists_denote at 1; [|intros; apply bounded_formula_denote_dec; eap_bound_more].
  setoid_rewrite bounded_exists_denote at 1; [|intros; apply bounded_formula_denote_dec; eap_bound_more].
  setoid_rewrite bounded_exists_denote at 1; [|intros; apply bounded_formula_denote_dec; eap_bound_more].
  do 4 (setoid_rewrite conjunction_denote at 1; try (apply bounded_formula_denote_dec; eap_bound_more)).
  setoid_rewrite field_formula_access.
  setoid_rewrite eap_pos_step_denote.
  unfold eap_lift4.
  cbn [term_denote extend_valuation succ arithmetic_fn1].
  repeat setoid_rewrite term_denote_lift.
  repeat rewrite N2Nat.inj_succ. unfold eap_pos_edge.
  split.
  - intros [n [Hn [c [Hc [m [Hm [d [Hd H]]]]]]]].
    exists n, c, m, d. split; [exact Hn |]. split; [exact Hc |].
    split; [exact Hm |]. split; [exact Hd | exact H].
  - intros [n [c [m [d [Hn [Hc [Hm [Hd H]]]]]]]].
    exists n. split; [exact Hn |]. exists c. split; [exact Hc |].
    exists m. split; [exact Hm |]. exists d. auto.
Qed.

Definition eap_pos_trace (A C : N) (w : nat) (B : N) (k : nat) (n c : N) : Prop :=
  n = field_at w A 0 /\ c = field_at w C 0 /\
  1 = field_at w A k /\ 2 = field_at w C k /\
  forall i, (i < k)%nat -> eap_pos_edge A C w B i.

Lemma eap_pos_trace_denote rho A C w B k n c :
  formula_denote rho (eap_pos_trace_formula A C w B k n c) <->
  eap_pos_trace (term_denote rho A) (term_denote rho C)
    (N.to_nat (term_denote rho w)) (term_denote rho B)
    (N.to_nat (term_denote rho k)) (term_denote rho n) (term_denote rho c).
Proof.
  unfold eap_pos_trace_formula.
  repeat rewrite conjunction_denote by (apply bounded_formula_denote_dec; eap_bound_more).
  rewrite !field_formula_access, bounded_forall_denote.
  cbn [formula_denote term_denote le succ one zero arithmetic_fn1 Nat.eqb extend_valuation].
  setoid_rewrite eap_pos_trace_edge_denote.
  cbn [term_denote extend_valuation].
  repeat setoid_rewrite term_denote_lift. unfold eap_pos_trace.
  split.
  - intros [Hn [Hc [He [Hf Hsteps]]]]. repeat split; try assumption.
    intros j Hj. specialize (Hsteps (N.of_nat j)). rewrite Nat2N.id in Hsteps.
    apply Hsteps; rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff;
      rewrite ?N2Nat.inj_succ, Nat2N.id; lia.
  - intros [Hn [Hc [He [Hf Hsteps]]]]. repeat split; try assumption.
    intros j Hj Hjk. apply Hsteps.
    rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff in Hjk.
    rewrite N2Nat.inj_succ in Hjk. lia.
Qed.

Definition eap_pos_valid (n c : N) : Prop :=
  exists p, n = Npos p /\ c = word_code (pos_bits p).

Lemma eap_pos_step_valid n c m d : eap_pos_step n c m d ->
  eap_pos_valid m d -> eap_pos_valid n c.
Proof.
  intros [_ H] [p [Hm Hd]]. subst m d. unfold word_code in H. cbn beta iota zeta in H.
  rewrite !code_bits_bits_code in H.
  destruct H as [[Hn [Hc _]] | [Hn [Hc _]]].
  - exists (xO p). split; [rewrite Hn; reflexivity | exact Hc].
  - exists (xI p). split; [rewrite Hn; lia | exact Hc].
Qed.

Lemma eap_pos_trace_invariant (f g : nat -> N) k :
  eap_pos_valid (f k) (g k) ->
  (forall i, (i < k)%nat -> eap_pos_step (f i) (g i) (f (S i)) (g (S i))) ->
  eap_pos_valid (f 0%nat) (g 0%nat).
Proof.
  induction k as [|k IH]; intros Hlast Hsteps; [exact Hlast |].
  apply IH.
  - eapply eap_pos_step_valid; [apply Hsteps; lia | exact Hlast].
  - intros i Hi. apply Hsteps. lia.
Qed.

Theorem eap_pos_trace_sound A C w B k n c :
  eap_pos_trace A C w B k n c -> eap_pos_valid n c.
Proof.
  intros [Hn [Hc [He [Hf Hsteps]]]]. rewrite Hn, Hc.
  apply (eap_pos_trace_invariant (fun i => field_at w A i) (fun i => field_at w C i)
    (k := k)).
  - rewrite <- He, <- Hf. exists xH. split; reflexivity.
  - intros i Hi. destruct (Hsteps i Hi) as (a & b & a' & b' & H1 & H2 & H3 & H4 & Ha & Hb & Ha' & Hb' & Hstep).
    now subst a b a' b'.
Qed.

Lemma eap_pos_bits_denote rho n c :
  formula_denote rho (eap_pos_bits_formula n c) <->
  exists k A C,
    k <= term_denote rho n /\
    A <= 2 ^ ((term_denote rho n + term_denote rho c + 1) * N.succ (term_denote rho n)) /\
    C <= 2 ^ ((term_denote rho n + term_denote rho c + 1) * N.succ (term_denote rho n)) /\
    eap_pos_trace A C (N.to_nat (N.succ (term_denote rho n + term_denote rho c)))
      (term_denote rho n + term_denote rho c) (N.to_nat k)
      (term_denote rho n) (term_denote rho c).
Proof.
  unfold eap_pos_bits_formula.
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec; eap_bound_more).
  setoid_rewrite bounded_exists_denote at 1; [|intros; apply bounded_formula_denote_dec; eap_bound_more].
  setoid_rewrite bounded_exists_denote at 1; [|intros; apply bounded_formula_denote_dec; eap_bound_more].
  setoid_rewrite eap_pos_trace_denote.
  cbn [term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift.
  unfold eap_pos_capacity, eap_pos_width.
  cbn [term_denote arithmetic_fn1 arithmetic_fn2 add succ mul exp2].
  replace (N.succ (term_denote rho n + term_denote rho c)) with
    (term_denote rho n + term_denote rho c + 1) by lia.
  split.
  - intros [k [Hk [A [HA [C [HC H]]]]]]. exists k, A, C. auto.
  - intros [k [A [C [Hk [HA [HC H]]]]]]. exists k. split; [exact Hk |].
    exists A. split; [exact HA |]. exists C. auto.
Qed.

Theorem eap_pos_bits_sound rho n c :
  formula_denote rho (eap_pos_bits_formula n c) ->
  eap_pos_valid (term_denote rho n) (term_denote rho c).
Proof.
  rewrite eap_pos_bits_denote. intros (k & A & C & Hk & HA & HC & H).
  now apply eap_pos_trace_sound in H.
Qed.

Print Assumptions eap_pos_bits_sound.
