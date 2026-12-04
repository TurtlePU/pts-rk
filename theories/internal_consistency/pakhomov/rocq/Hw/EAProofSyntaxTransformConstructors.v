(** Numerical constructor relations used by capture-avoiding syntax graphs.
    Code-hole bounds hold before the holes have been decoded as typed syntax. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics EAProofSyntaxPatterns EAProofSyntaxPatternSemantics
  EAProofSyntaxTree EAProofSyntaxHConstructors.
Set Implicit Arguments.
Open Scope N_scope.

Definition eapt_termcode t := word_code (tree_bits (enc_term t)).
Definition eapt_formcode p := word_code (tree_bits (enc_formula p)).

Inductive eapt_code_hole (i : nat) : eap_pattern -> Prop :=
| EAPTHole : eapt_code_hole i (EAPCode i)
| EAPTHoleLeft p q : eapt_code_hole i p -> eapt_code_hole i (EAPFork p q)
| EAPTHoleRight p q : eapt_code_hole i q -> eapt_code_hole i (EAPFork p q).

Theorem eapt_code_hole_bound i p : eapt_code_hole i p -> forall codes nums c,
  eap_pattern_relation p codes nums c -> codes i <= c.
Proof.
  intro H. induction H; intros codes nums c Hc; cbn [eap_pattern_relation] in Hc.
  - lia.
  - destruct Hc as [a [Ha [b [Hb [Hfork [Hp Hq]]]]]].
    specialize (IHeapt_code_hole codes nums a Hp). lia.
  - destruct Hc as [a [Ha [b [Hb [Hfork [Hp Hq]]]]]].
    specialize (IHeapt_code_hole codes nums b Hq). lia.
Qed.

Theorem eapt_code_hole_strict i p q codes nums c :
  (eapt_code_hole i p \/ eapt_code_hole i q) ->
  eap_pattern_relation (EAPFork p q) codes nums c -> codes i < c.
Proof.
  intros H [a [Ha [b [Hb [Hfork [Hp Hq]]]]]].
  destruct (eap_fork_arithmetic_decreases Hfork) as [Hac Hbc].
  destruct H as [H|H]; [pose proof (@eapt_code_hole_bound i p H codes nums a Hp)
    |pose proof (@eapt_code_hole_bound i q H codes nums b Hq)]; lia.
Qed.

Definition eapt_fn0_pattern := EAPFork (EAPFixed (Atom 1)) (EAPNatural 0).
Definition eapt_fn1_pattern := EAPFork (EAPFixed (Atom 2))
  (EAPFork (EAPNatural 0) (EAPCode 0)).
Definition eapt_fn2_pattern := EAPFork (EAPFixed (Atom 3))
  (EAPFork (EAPNatural 0) (EAPFork (EAPCode 0) (EAPCode 1))).

Definition eapt_pform p a b f c := eap_pattern_formula p
  (fun i => match i with O => a | _ => b end) (fun _ => f) c.
Definition eapt_prel p (a b f c : N) := eap_pattern_relation p
  (fun i => match i with O => a | _ => b end) (fun _ => f) c.

Theorem eapt_pform_denote rho p a b f c :
  formula_denote rho (eapt_pform p a b f c) <->
  eapt_prel p (term_denote rho a) (term_denote rho b) (term_denote rho f) (term_denote rho c).
Proof.
  unfold eapt_pform, eapt_prel. rewrite eap_pattern_denote.
  apply eap_pattern_relation_ext; intros [|i]; reflexivity.
Qed.

Theorem eapt_prel_typed p a b f c :
  eapt_prel p (word_code (tree_bits a)) (word_code (tree_bits b)) f c <->
  c = word_code (tree_bits (eap_pattern_tree
    (fun i => match i with O => a | _ => b end) (fun _ => N.to_nat f) p)).
Proof.
  rewrite <- (@eap_pattern_relation_correct p
    (fun i => match i with O => a | _ => b end) (fun _ => N.to_nat f) c).
  unfold eapt_prel. apply eap_pattern_relation_ext.
  - intros [|i]; reflexivity.
  - intro i. now rewrite N2Nat.id.
Qed.

Lemma eapt_var_relation n c : eapt_prel eap_var_pattern 0 0 n c <-> c = eapt_termcode (Var (N.to_nat n)).
Proof.
  change (eapt_prel eap_var_pattern (word_code (tree_bits (Atom 0)))
    (word_code (tree_bits (Atom 0))) n c <-> c = eapt_termcode (Var (N.to_nat n))).
  apply eapt_prel_typed.
Qed.

Lemma eapt_fn0_relation f c : eapt_prel eapt_fn0_pattern 0 0 f c <-> c = eapt_termcode (Fn0 (N.to_nat f)).
Proof.
  change (eapt_prel eapt_fn0_pattern (word_code (tree_bits (Atom 0)))
    (word_code (tree_bits (Atom 0))) f c <-> c = eapt_termcode (Fn0 (N.to_nat f))).
  apply eapt_prel_typed.
Qed.

Lemma eapt_fn1_relation f a c t : a = eapt_termcode t ->
  (eapt_prel eapt_fn1_pattern a 0 f c <-> c = eapt_termcode (Fn1 (N.to_nat f) t)).
Proof.
  intro H; subst a. change (eapt_prel eapt_fn1_pattern (eapt_termcode t)
    (word_code (tree_bits (Atom 0))) f c <-> c = eapt_termcode (Fn1 (N.to_nat f) t)).
  apply eapt_prel_typed.
Qed.

Lemma eapt_fn2_relation f a b c t u : a = eapt_termcode t -> b = eapt_termcode u ->
  (eapt_prel eapt_fn2_pattern a b f c <-> c = eapt_termcode (Fn2 (N.to_nat f) t u)).
Proof. intros H K; subst a b. apply eapt_prel_typed. Qed.

Lemma eapt_fn1_decrease f a c : eapt_prel eapt_fn1_pattern a 0 f c -> a < c.
Proof. apply (@eapt_code_hole_strict 0); right; apply EAPTHoleRight, EAPTHole. Qed.
Lemma eapt_fn2_decrease f a b c : eapt_prel eapt_fn2_pattern a b f c -> a < c /\ b < c.
Proof.
  intro H. split.
  - refine (@eapt_code_hole_strict 0 (EAPFixed (Atom 3))
      (EAPFork (EAPNatural 0) (EAPFork (EAPCode 0) (EAPCode 1)))
      (fun i => match i with O => a | _ => b end) (fun _ => f) c _ H).
    right. apply EAPTHoleRight, EAPTHoleLeft, EAPTHole.
  - refine (@eapt_code_hole_strict 1 (EAPFixed (Atom 3))
      (EAPFork (EAPNatural 0) (EAPFork (EAPCode 0) (EAPCode 1)))
      (fun i => match i with O => a | _ => b end) (fun _ => f) c _ H).
    right. apply EAPTHoleRight, EAPTHoleRight, EAPTHole.
Qed.

Lemma eapt_atom_index_bound n : n < word_code (tree_bits (Atom (N.to_nat n))).
Proof.
  rewrite <- N.compare_lt_iff, N2Nat.inj_compare, Nat.compare_lt_iff.
  exact (tree_code_atom_bound (Atom (N.to_nat n))).
Qed.

Lemma eapt_var_index_bound n c : eapt_prel eap_var_pattern 0 0 n c -> n < c.
Proof.
  intro H. apply eapt_var_relation in H. subst c.
  pose proof (eapt_atom_index_bound n).
  pose proof (eap_fork_code_decreases (Atom 0) (Atom (N.to_nat n))).
  unfold eapt_termcode. cbn [enc_term]. lia.
Qed.

Print Assumptions eapt_code_hole_strict.
Print Assumptions eapt_fn2_relation.
