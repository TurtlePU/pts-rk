(** Compositional arithmetic graphs for fixed version-one tree contexts.
    Natural fields and already encoded subtrees are distinct hole kinds.
    The compiler introduces only bounded constructor witnesses. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics TraceFormulas EAProofSyntaxV1 EAProofSyntaxAtoms
  EAProofSyntaxAtomsCorrect EAProofSyntaxTree.
Set Implicit Arguments.
Open Scope N_scope.

Fixpoint eap_positive_literal (p : positive) : term :=
  match p with
  | xH => one
  | xO q => mul (succ one) (eap_positive_literal q)
  | xI q => succ (mul (succ one) (eap_positive_literal q))
  end.
Definition eap_literal (n : N) : term := match n with N0 => zero | Npos p => eap_positive_literal p end.
Lemma eap_positive_literal_denote rho p : term_denote rho (eap_positive_literal p) = Npos p.
Proof.
  induction p; cbn [eap_positive_literal term_denote one zero succ mul arithmetic_fn1 arithmetic_fn2];
    rewrite ?IHp; lia.
Qed.
Lemma eap_literal_denote rho n : term_denote rho (eap_literal n) = n.
Proof. destruct n; [reflexivity | apply eap_positive_literal_denote]. Qed.
Lemma eap_literal_language n : term_wf TEA (eap_literal n) = true.
Proof. destruct n; [reflexivity |]. cbn [eap_literal]. induction p;
  cbn [eap_positive_literal term_wf fn0_ok fn1_ok fn2_ok one succ zero mul Nat.eqb Nat.leb];
  rewrite ?IHp; reflexivity. Qed.
Lemma eap_literal_scoped k n : scoped_term k (eap_literal n) = true.
Proof. destruct n; [reflexivity |]. cbn [eap_literal]. induction p;
  cbn [eap_positive_literal scoped_term one succ zero mul];
  rewrite ?IHp; reflexivity. Qed.

Inductive eap_pattern : Type :=
| EAPCode : nat -> eap_pattern
| EAPNatural : nat -> eap_pattern
| EAPFixed : code_tree -> eap_pattern
| EAPFork : eap_pattern -> eap_pattern -> eap_pattern.

Fixpoint eap_pattern_tree (codes : nat -> code_tree) (naturals : nat -> nat) p : code_tree :=
  match p with
  | EAPCode i => codes i
  | EAPNatural i => Atom (naturals i)
  | EAPFixed t => t
  | EAPFork a b => Fork (eap_pattern_tree codes naturals a) (eap_pattern_tree codes naturals b)
  end.

Definition eap_lift_slots (f : nat -> term) := fun i => ren_term S (ren_term S (f i)).
Fixpoint eap_pattern_formula (p : eap_pattern) (codes naturals : nat -> term) (c : term) : formula :=
  match p with
  | EAPCode i => Eq c (codes i)
  | EAPNatural i => eap_atom_formula (naturals i) c
  | EAPFixed t => Eq c (eap_literal (word_code (tree_bits t)))
  | EAPFork a b => bounded_exists c (bounded_exists (ren_term S c)
      (And (eap_fork_formula (Var 1) (Var 0) (ren_term S (ren_term S c)))
        (And (eap_pattern_formula a (eap_lift_slots codes) (eap_lift_slots naturals) (Var 1))
          (eap_pattern_formula b (eap_lift_slots codes) (eap_lift_slots naturals) (Var 0)))))
  end.

Lemma eap_pattern_bounded p codes naturals c : bounded (eap_pattern_formula p codes naturals c).
Proof.
  revert codes naturals c. induction p; intros; cbn [eap_pattern_formula].
  - apply B_Eq.
  - apply eap_atom_bounded.
  - apply B_Eq.
  - apply bounded_exists_bounded, bounded_exists_bounded, arithmetic_bounded_and;
      [apply eap_fork_bounded | apply arithmetic_bounded_and; auto].
Qed.

Lemma eap_pattern_language p codes naturals c :
  (forall i, term_wf TEA (codes i) = true) ->
  (forall i, term_wf TEA (naturals i) = true) -> term_wf TEA c = true ->
  formula_wf TEA (eap_pattern_formula p codes naturals c) = true.
Proof.
  revert codes naturals c. induction p as [i|i|t|p1 IHp1 p2 IHp2]; intros codes naturals c HC HN Hc; cbn [eap_pattern_formula].
  - cbn. now rewrite Hc, HC.
  - apply eap_atom_language; auto.
  - cbn [formula_wf]. now rewrite Hc, eap_literal_language.
  - apply bounded_exists_language; [exact Hc |].
    apply bounded_exists_language; [now rewrite term_wf_ren |].
    unfold And; cbn [formula_wf]. rewrite eap_fork_language by
      (repeat rewrite term_wf_ren; auto).
    rewrite IHp1, IHp2; try reflexivity; intro i; unfold eap_lift_slots;
      repeat rewrite term_wf_ren; auto.
Qed.

Lemma eap_pattern_correct rho p codes naturals trees nums c :
  (forall i, term_denote rho (codes i) = word_code (tree_bits (trees i))) ->
  (forall i, term_denote rho (naturals i) = N.of_nat (nums i)) ->
  (formula_denote rho (eap_pattern_formula p codes naturals c) <->
    term_denote rho c = word_code (tree_bits (eap_pattern_tree trees nums p))).
Proof.
  revert rho codes naturals c. induction p as [i|i|t|p1 IHp1 p2 IHp2]; intros rho codes naturals c HC HN;
    cbn [eap_pattern_formula eap_pattern_tree].
  - cbn [formula_denote]. now rewrite HC.
  - apply eap_atom_natural, HN.
  - cbn [formula_denote]. now rewrite eap_literal_denote.
  - rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec,
      bounded_exists_bounded, arithmetic_bounded_and; [apply eap_fork_bounded |
      apply arithmetic_bounded_and; apply eap_pattern_bounded]).
    setoid_rewrite bounded_exists_denote at 1; [|intros; apply bounded_formula_denote_dec,
      arithmetic_bounded_and; [apply eap_fork_bounded |
      apply arithmetic_bounded_and; apply eap_pattern_bounded]].
    do 2 (setoid_rewrite conjunction_denote at 1; try (apply bounded_formula_denote_dec;
      first [apply eap_fork_bounded | apply eap_pattern_bounded |
        apply arithmetic_bounded_and; apply eap_pattern_bounded])).
    assert (HL : forall a b,
      formula_denote (extend_valuation b (extend_valuation a rho))
        (eap_pattern_formula p1 (eap_lift_slots codes) (eap_lift_slots naturals) (Var 1)) <->
      a = word_code (tree_bits (eap_pattern_tree trees nums p1))).
    { intros a b. apply IHp1; intro i; unfold eap_lift_slots; rewrite !term_denote_lift; auto. }
    assert (HR : forall a b,
      formula_denote (extend_valuation b (extend_valuation a rho))
        (eap_pattern_formula p2 (eap_lift_slots codes) (eap_lift_slots naturals) (Var 0)) <->
      b = word_code (tree_bits (eap_pattern_tree trees nums p2))).
    { intros a b. apply IHp2; intro i; unfold eap_lift_slots; rewrite !term_denote_lift; auto. }
    setoid_rewrite HL. setoid_rewrite HR. setoid_rewrite eap_fork_arithmetic_denote.
    cbn [term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift.
    split.
    + intros (a & Ha & b & Hb & Hfork & Heqa & Heqb). subst a b.
      now apply eap_fork_arithmetic_trees in Hfork.
    + intro Hc. assert (Hfork : eap_fork_arithmetic
        (word_code (tree_bits (eap_pattern_tree trees nums p1)))
        (word_code (tree_bits (eap_pattern_tree trees nums p2))) (term_denote rho c)).
      { apply eap_fork_arithmetic_trees. exact Hc. }
      destruct (eap_fork_arithmetic_decreases Hfork) as [Ha Hb].
      exists (word_code (tree_bits (eap_pattern_tree trees nums p1))). split; [lia |].
      exists (word_code (tree_bits (eap_pattern_tree trees nums p2))). split; [lia |].
      split; [exact Hfork | split; reflexivity].
Qed.

Print Assumptions eap_pattern_correct.
