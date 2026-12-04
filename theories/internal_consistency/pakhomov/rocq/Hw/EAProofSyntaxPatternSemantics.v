(** Value-only semantics of the literal context compiler, including inputs
    whose code holes have not yet been validated as typed syntax. *)
From Stdlib Require Import NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics TraceFormulas EAProofSyntaxV1 EAProofSyntaxAtoms EAProofSyntaxAtomsCorrect
  EAProofSyntaxTree EAProofSyntaxPatterns.
Set Implicit Arguments.
Open Scope N_scope.

Fixpoint eap_pattern_relation p (codes naturals : nat -> N) (c : N) : Prop :=
  match p with
  | EAPCode i => c = codes i
  | EAPNatural i => c = word_code (tree_bits (Atom (N.to_nat (naturals i))))
  | EAPFixed t => c = word_code (tree_bits t)
  | EAPFork a b => exists x, x <= c /\ exists y, y <= c /\
      eap_fork_arithmetic x y c /\ eap_pattern_relation a codes naturals x /\
        eap_pattern_relation b codes naturals y
  end.

Lemma eap_pattern_relation_ext p codes naturals codes' naturals' c :
  (forall i, codes i = codes' i) -> (forall i, naturals i = naturals' i) ->
  (eap_pattern_relation p codes naturals c <-> eap_pattern_relation p codes' naturals' c).
Proof.
  revert c. induction p as [i|i|t|p IHp q IHq]; intros c HC HN; cbn [eap_pattern_relation].
  - now rewrite HC.
  - now rewrite HN.
  - reflexivity.
  - setoid_rewrite (IHp _ HC HN). setoid_rewrite (IHq _ HC HN). reflexivity.
Qed.

Theorem eap_pattern_denote rho p codes naturals c :
  formula_denote rho (eap_pattern_formula p codes naturals c) <->
  eap_pattern_relation p (fun i => term_denote rho (codes i))
    (fun i => term_denote rho (naturals i)) (term_denote rho c).
Proof.
  revert rho codes naturals c. induction p as [i|i|t|p IHp q IHq]; intros rho codes naturals c;
    cbn [eap_pattern_formula eap_pattern_relation].
  - reflexivity.
  - apply eap_atom_correct.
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
        (eap_pattern_formula p (eap_lift_slots codes) (eap_lift_slots naturals) (Var 1)) <->
      eap_pattern_relation p (fun i => term_denote rho (codes i))
        (fun i => term_denote rho (naturals i)) a).
    { intros a b. rewrite IHp. apply eap_pattern_relation_ext; intros i;
        unfold eap_lift_slots; now rewrite !term_denote_lift. }
    assert (HR : forall a b,
      formula_denote (extend_valuation b (extend_valuation a rho))
        (eap_pattern_formula q (eap_lift_slots codes) (eap_lift_slots naturals) (Var 0)) <->
      eap_pattern_relation q (fun i => term_denote rho (codes i))
        (fun i => term_denote rho (naturals i)) b).
    { intros a b. rewrite IHq. apply eap_pattern_relation_ext; intros i;
        unfold eap_lift_slots; now rewrite !term_denote_lift. }
    setoid_rewrite HL. setoid_rewrite HR. setoid_rewrite eap_fork_arithmetic_denote.
    cbn [term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift. reflexivity.
Qed.

Lemma eap_pattern_relation_correct p trees nums c :
  eap_pattern_relation p (fun i => word_code (tree_bits (trees i)))
    (fun i => N.of_nat (nums i)) c <->
  c = word_code (tree_bits (eap_pattern_tree trees nums p)).
Proof.
  revert c. induction p as [i|i|t|p IHp q IHq]; intro c;
    cbn [eap_pattern_relation eap_pattern_tree].
  - reflexivity.
  - now rewrite Nat2N.id.
  - reflexivity.
  - setoid_rewrite IHp. setoid_rewrite IHq. split.
    + intros (a & Ha & b & Hb & Hfork & Heqa & Heqb). subst a b.
      now apply eap_fork_arithmetic_trees in Hfork.
    + intro Hc. assert (Hfork : eap_fork_arithmetic
        (word_code (tree_bits (eap_pattern_tree trees nums p)))
        (word_code (tree_bits (eap_pattern_tree trees nums q))) c).
      { apply eap_fork_arithmetic_trees. exact Hc. }
      destruct (eap_fork_arithmetic_decreases Hfork) as [Ha Hb].
      exists (word_code (tree_bits (eap_pattern_tree trees nums p))). split; [lia |].
      exists (word_code (tree_bits (eap_pattern_tree trees nums q))). split; [lia |].
      split; [exact Hfork | split; reflexivity].
Qed.

Print Assumptions eap_pattern_denote.
Print Assumptions eap_pattern_relation_correct.
