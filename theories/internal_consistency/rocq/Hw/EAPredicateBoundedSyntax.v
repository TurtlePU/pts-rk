(** Bounded predicate matrices for fixed quantifier-free EA formulas.
    The extra cap variable is checked by its own complete term graph. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAPredicateNormalization EAPredicateBoundedTerms.
Unset Implicit Arguments.

Fixpoint epb_quantifier_freeb (p : formula) : bool :=
  match p with
  | Imp p q => epb_quantifier_freeb p && epb_quantifier_freeb q
  | Not p => epb_quantifier_freeb p
  | All _ => false
  | _ => true
  end.
Fixpoint epb_formula_bound (p : formula) : term :=
  match p with
  | Eq a b | Rel2 _ a b => add (epb_term_bound a) (epb_term_bound b)
  | Imp p q => add (epb_formula_bound p) (epb_formula_bound q)
  | Not p => epb_formula_bound p
  | _ => zero
  end.
Definition epb_binary_atom (ordered : bool) a b f cap :=
  bounded_exists (Var cap) (bounded_exists (Var (S cap))
    (And (epb_term_graph a (epn_lift_slots (epn_lift_slots f)) 1 (S (S cap)))
      (And (epb_term_graph b (epn_lift_slots (epn_lift_slots f)) 0 (S (S cap)))
        (if ordered then le (Var 1) (Var 0) else Eq (Var 1) (Var 0))))).
Definition epb_false cap := Not (Eq (Var cap) (Var cap)).
Fixpoint epb_formula (p : formula) (f : nat -> nat) (cap : nat) : formula :=
  match p with
  | Eq a b => epb_binary_atom false a b f cap
  | Rel2 0 a b => epb_binary_atom true a b f cap
  | Imp p q => Imp (epb_formula p f cap) (epb_formula q f cap)
  | Not p => Not (epb_formula p f cap)
  | _ => epb_false cap
  end.
Definition epb_matrix p f cap :=
  And (epb_term_graph (epb_formula_bound p) f cap cap) (epb_formula p f cap).
Definition epb_existential_formula p := Ex (epb_matrix p S 0).
Definition epb_normalize_qf p : option formula :=
  if delta0b TEA p && epb_quantifier_freeb p then Some (epb_existential_formula p) else None.

Theorem epb_formula_bound_scoped p n : scoped n p = true -> scoped_term n (epb_formula_bound p) = true.
Proof.
  induction p; cbn [epb_formula_bound]; try reflexivity.
  - cbn [scoped]. intro H. apply andb_true_iff in H as [Ha Hb].
    cbn [add scoped_term]. now rewrite (epb_term_bound_scoped t n Ha), (epb_term_bound_scoped t0 n Hb).
  - cbn [scoped]. intro H. apply andb_true_iff in H as [Ha Hb].
    cbn [add scoped_term]. now rewrite (epb_term_bound_scoped t n Ha), (epb_term_bound_scoped t0 n Hb).
  - cbn [scoped]. intro H. apply andb_true_iff in H as [Ha Hb].
    cbn [add scoped_term]. now rewrite (IHp1 Ha), (IHp2 Hb).
  - exact IHp.
Qed.

Theorem epb_binary_atom_language ordered a b f cap :
  formula_wf TPred (epb_binary_atom ordered a b f cap) = true.
Proof.
  unfold epb_binary_atom. cbn [bounded_exists And formula_wf term_wf ren_term le].
  rewrite !epb_term_graph_language. destruct ordered; reflexivity.
Qed.
Theorem epb_formula_language p f cap : formula_wf TPred (epb_formula p f cap) = true.
Proof.
  induction p; cbn [epb_formula]; try reflexivity.
  - apply epb_binary_atom_language.
  - destruct n; [apply epb_binary_atom_language|reflexivity].
  - cbn [formula_wf]. now rewrite IHp1, IHp2.
  - exact IHp.
Qed.
Theorem epb_binary_atom_bounded ordered a b f cap : bounded (epb_binary_atom ordered a b f cap).
Proof.
  apply bounded_exists_bounded, bounded_exists_bounded, arithmetic_bounded_and;
    [apply epb_term_graph_bounded|].
  apply arithmetic_bounded_and; [apply epb_term_graph_bounded|]. destruct ordered; constructor.
Qed.
Theorem epb_formula_bounded p f cap : bounded (epb_formula p f cap).
Proof.
  induction p; cbn [epb_formula]; try (apply B_Not, B_Eq).
  - apply epb_binary_atom_bounded.
  - destruct n; [apply epb_binary_atom_bounded|apply B_Not, B_Eq].
  - now apply B_Imp.
  - now apply B_Not.
Qed.
Theorem epb_matrix_delta0 p f cap : delta0b TPred (epb_matrix p f cap) = true.
Proof.
  apply delta0b_correct. split.
  - unfold epb_matrix. cbn [And formula_wf]. now rewrite epb_term_graph_language, epb_formula_language.
  - apply arithmetic_bounded_and; [apply epb_term_graph_bounded|apply epb_formula_bounded].
Qed.

Lemma epb_binary_atom_scoped ordered a b n m f cap :
  scoped_term n a = true -> scoped_term n b = true ->
  (forall i, i < n -> f i < m) -> cap < m -> scoped m (epb_binary_atom ordered a b f cap) = true.
Proof.
  intros Ha Hb Hf HC. apply bounded_exists_scoped; [cbn; now apply Nat.ltb_lt|].
  apply bounded_exists_scoped; [cbn; apply Nat.ltb_lt; lia|]. cbn [And scoped].
  rewrite (epb_term_graph_scoped a n (S (S m)) (epn_lift_slots (epn_lift_slots f)) 1 (S (S cap)) Ha),
    (epb_term_graph_scoped b n (S (S m)) (epn_lift_slots (epn_lift_slots f)) 0 (S (S cap)) Hb).
  - destruct ordered; reflexivity.
  - intros i Hi. unfold epn_lift_slots. specialize (Hf i Hi). lia.
  - lia.
  - lia.
  - intros i Hi. unfold epn_lift_slots. specialize (Hf i Hi). lia.
  - lia.
  - lia.
Qed.

Theorem epb_formula_scoped p n m f cap : scoped n p = true ->
  (forall i, i < n -> f i < m) -> cap < m -> scoped m (epb_formula p f cap) = true.
Proof.
  revert n m f cap. induction p; intros bound m f cap Hs Hf HC; cbn [epb_formula].
  - cbn [scoped] in Hs. apply andb_true_iff in Hs as [Ha Hb].
    exact (epb_binary_atom_scoped false t t0 bound m f cap Ha Hb Hf HC).
  - unfold epb_false. cbn [scoped scoped_term]. apply andb_true_iff; split; now apply Nat.ltb_lt.
  - destruct n.
    + cbn [scoped] in Hs. apply andb_true_iff in Hs as [Ha Hb].
      exact (epb_binary_atom_scoped true t t0 bound m f cap Ha Hb Hf HC).
    + unfold epb_false. cbn [scoped scoped_term]. apply andb_true_iff; split; now apply Nat.ltb_lt.
  - unfold epb_false. cbn [scoped scoped_term]. apply andb_true_iff; split; now apply Nat.ltb_lt.
  - cbn [scoped] in Hs. apply andb_true_iff in Hs as [Hp Hq].
    cbn [scoped]. now rewrite (IHp1 bound m f cap Hp Hf HC), (IHp2 bound m f cap Hq Hf HC).
  - cbn [scoped]. exact (IHp bound m f cap Hs Hf HC).
  - unfold epb_false. cbn [scoped scoped_term]. apply andb_true_iff; split; now apply Nat.ltb_lt.
Qed.

Theorem epb_matrix_scoped p n m f cap : scoped n p = true ->
  (forall i, i < n -> f i < m) -> cap < m -> scoped m (epb_matrix p f cap) = true.
Proof.
  intros Hs Hf HC. unfold epb_matrix. cbn [And scoped].
  rewrite (epb_term_graph_scoped (epb_formula_bound p) n m f cap cap
    (epb_formula_bound_scoped p n Hs) Hf HC HC), (epb_formula_scoped p n m f cap Hs Hf HC).
  reflexivity.
Qed.

Theorem epb_normalize_qf_guard p q : epb_normalize_qf p = Some q ->
  delta0b TEA p = true /\ epb_quantifier_freeb p = true /\ q = epb_existential_formula p.
Proof.
  unfold epb_normalize_qf. destruct (delta0b TEA p && epb_quantifier_freeb p) eqn:H;
    [|discriminate]. intro E. inversion E; subst q. apply andb_true_iff in H. tauto.
Qed.

Print Assumptions epb_matrix_delta0.
Print Assumptions epb_matrix_scoped.
Print Assumptions epb_normalize_qf_guard.
