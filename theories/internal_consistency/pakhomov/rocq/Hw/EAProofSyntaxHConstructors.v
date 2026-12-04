(** Fixed constructor graphs for the H signature, using the frozen typed
    tree encoding.  Their arguments are numerical codes, not closed terms
    or closed formulas. *)
From Stdlib Require Import Bool.Bool NArith.NArith Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics EAProofSyntaxPatterns EAProofSyntaxTree.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_unary_formula p a c :=
  eap_pattern_formula p (fun _ => a) (fun _ => zero) c.
Definition eap_binary_formula p a b c :=
  eap_pattern_formula p (fun i => match i with O => a | _ => b end) (fun _ => zero) c.

Definition eap_var_pattern := EAPFork (EAPFixed (Atom 0)) (EAPNatural 0).
Definition eap_vh_pattern := EAPFork (EAPFixed (Atom 2))
  (EAPFork (EAPFixed (Atom 0)) (EAPCode 0)).
Definition eap_eq_pattern := EAPFork (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1)).
Definition eap_mem_pattern := EAPFork (EAPFixed (Atom 2))
  (EAPFork (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1))).
Definition eap_imp_pattern := EAPFork (EAPFixed (Atom 4)) (EAPFork (EAPCode 0) (EAPCode 1)).
Definition eap_not_pattern := EAPFork (EAPFixed (Atom 5)) (EAPCode 0).
Definition eap_all_pattern := EAPFork (EAPFixed (Atom 6)) (EAPCode 0).

Definition eap_h_var_formula n c :=
  eap_pattern_formula eap_var_pattern (fun _ => eap_literal 4) (fun _ => n) c.
Definition eap_h_vh_formula := eap_unary_formula eap_vh_pattern.
Definition eap_h_eq_formula := eap_binary_formula eap_eq_pattern.
Definition eap_h_mem_formula := eap_binary_formula eap_mem_pattern.
Definition eap_h_imp_formula := eap_binary_formula eap_imp_pattern.
Definition eap_h_not_formula := eap_unary_formula eap_not_pattern.
Definition eap_h_all_formula := eap_unary_formula eap_all_pattern.

Lemma eap_unary_correct rho p a c t : term_denote rho a = word_code (tree_bits t) ->
  (formula_denote rho (eap_unary_formula p a c) <->
   term_denote rho c = word_code (tree_bits (eap_pattern_tree (fun _ => t) (fun _ => 0%nat) p))).
Proof. intro Ha. apply eap_pattern_correct; intros; auto. Qed.
Lemma eap_binary_correct rho p a b c t u :
  term_denote rho a = word_code (tree_bits t) -> term_denote rho b = word_code (tree_bits u) ->
  (formula_denote rho (eap_binary_formula p a b c) <->
   term_denote rho c = word_code (tree_bits (eap_pattern_tree
     (fun i => match i with O => t | _ => u end) (fun _ => 0%nat) p))).
Proof. intros Ha Hb. apply eap_pattern_correct; intros [|i]; auto. Qed.

Theorem eap_h_var_correct rho n c k : term_denote rho n = N.of_nat k ->
  (formula_denote rho (eap_h_var_formula n c) <->
   term_denote rho c = word_code (tree_bits (enc_term (Var k)))).
Proof.
  intro Hn. apply (@eap_pattern_correct rho eap_var_pattern (fun _ => eap_literal 4)
    (fun _ => n) (fun _ => Atom 0) (fun _ => k) c); auto.
Qed.
Theorem eap_h_vh_correct rho a c t : term_denote rho a = word_code (tree_bits (enc_term t)) ->
  (formula_denote rho (eap_h_vh_formula a c) <->
   term_denote rho c = word_code (tree_bits (enc_term (vh t)))).
Proof. apply eap_unary_correct. Qed.
Theorem eap_h_eq_correct rho a b c t u :
  term_denote rho a = word_code (tree_bits (enc_term t)) ->
  term_denote rho b = word_code (tree_bits (enc_term u)) ->
  (formula_denote rho (eap_h_eq_formula a b c) <->
   term_denote rho c = word_code (tree_bits (enc_formula (Eq t u)))).
Proof. apply eap_binary_correct. Qed.
Theorem eap_h_mem_correct rho a b c t u :
  term_denote rho a = word_code (tree_bits (enc_term t)) ->
  term_denote rho b = word_code (tree_bits (enc_term u)) ->
  (formula_denote rho (eap_h_mem_formula a b c) <->
   term_denote rho c = word_code (tree_bits (enc_formula (mem t u)))).
Proof. apply eap_binary_correct. Qed.
Theorem eap_h_imp_correct rho a b c p q :
  term_denote rho a = word_code (tree_bits (enc_formula p)) ->
  term_denote rho b = word_code (tree_bits (enc_formula q)) ->
  (formula_denote rho (eap_h_imp_formula a b c) <->
   term_denote rho c = word_code (tree_bits (enc_formula (Imp p q)))).
Proof. apply eap_binary_correct. Qed.
Theorem eap_h_not_correct rho a c p : term_denote rho a = word_code (tree_bits (enc_formula p)) ->
  (formula_denote rho (eap_h_not_formula a c) <->
   term_denote rho c = word_code (tree_bits (enc_formula (Not p)))).
Proof. apply eap_unary_correct. Qed.
Theorem eap_h_all_correct rho a c p : term_denote rho a = word_code (tree_bits (enc_formula p)) ->
  (formula_denote rho (eap_h_all_formula a c) <->
   term_denote rho c = word_code (tree_bits (enc_formula (All p)))).
Proof. apply eap_unary_correct. Qed.

Inductive eap_subtree : code_tree -> code_tree -> Prop :=
| EAPSubSelf t : eap_subtree t t
| EAPSubLeft t a b : eap_subtree t a -> eap_subtree t (Fork a b)
| EAPSubRight t a b : eap_subtree t b -> eap_subtree t (Fork a b).

Lemma eap_fork_code_decreases a b :
  word_code (tree_bits a) < word_code (tree_bits (Fork a b)) /\
  word_code (tree_bits b) < word_code (tree_bits (Fork a b)).
Proof. apply eap_fork_arithmetic_decreases, eap_fork_arithmetic_trees. reflexivity. Qed.
Lemma eap_subtree_bound t u : eap_subtree t u -> word_code (tree_bits t) <= word_code (tree_bits u).
Proof.
  intro H. induction H; [reflexivity | |];
    pose proof (eap_fork_code_decreases a b); lia.
Qed.
Lemma eap_subtree_left_strict t a b : eap_subtree t a ->
  word_code (tree_bits t) < word_code (tree_bits (Fork a b)).
Proof. intro H. apply eap_subtree_bound in H. pose proof (eap_fork_code_decreases a b). lia. Qed.
Lemma eap_subtree_right_strict t a b : eap_subtree t b ->
  word_code (tree_bits t) < word_code (tree_bits (Fork a b)).
Proof. intro H. apply eap_subtree_bound in H. pose proof (eap_fork_code_decreases a b). lia. Qed.

Lemma eap_vh_code_bound t :
  word_code (tree_bits (enc_term t)) < word_code (tree_bits (enc_term (vh t))).
Proof. apply eap_subtree_right_strict, EAPSubRight, EAPSubSelf. Qed.
Lemma eap_eq_code_bounds t u :
  word_code (tree_bits (enc_term t)) < word_code (tree_bits (enc_formula (Eq t u))) /\
  word_code (tree_bits (enc_term u)) < word_code (tree_bits (enc_formula (Eq t u))).
Proof. split; apply eap_subtree_right_strict; [apply EAPSubLeft | apply EAPSubRight]; apply EAPSubSelf. Qed.
Lemma eap_mem_code_bounds t u :
  word_code (tree_bits (enc_term t)) < word_code (tree_bits (enc_formula (mem t u))) /\
  word_code (tree_bits (enc_term u)) < word_code (tree_bits (enc_formula (mem t u))).
Proof. split; apply eap_subtree_right_strict, EAPSubRight;
  [apply EAPSubLeft | apply EAPSubRight]; apply EAPSubSelf. Qed.
Lemma eap_imp_code_bounds p q :
  word_code (tree_bits (enc_formula p)) < word_code (tree_bits (enc_formula (Imp p q))) /\
  word_code (tree_bits (enc_formula q)) < word_code (tree_bits (enc_formula (Imp p q))).
Proof. split; apply eap_subtree_right_strict; [apply EAPSubLeft | apply EAPSubRight]; apply EAPSubSelf. Qed.
Lemma eap_not_code_bound p :
  word_code (tree_bits (enc_formula p)) < word_code (tree_bits (enc_formula (Not p))).
Proof. apply eap_subtree_right_strict, EAPSubSelf. Qed.
Lemma eap_all_code_bound p :
  word_code (tree_bits (enc_formula p)) < word_code (tree_bits (enc_formula (All p))).
Proof. apply eap_subtree_right_strict, EAPSubSelf. Qed.

Print Assumptions eap_h_var_correct.
Print Assumptions eap_h_vh_correct.
Print Assumptions eap_h_eq_correct.
Print Assumptions eap_h_mem_correct.
Print Assumptions eap_h_imp_correct.
Print Assumptions eap_h_not_correct.
Print Assumptions eap_h_all_correct.
