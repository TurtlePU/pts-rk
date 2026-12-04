(** A bounded diagram for substitution on raw typed terms.  All four frozen
    term constructors are retained, including foreign symbol numbers.  The
    supplied bounded variable template is the only operation-specific part. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics TraceFormulas EAProofSyntaxPatterns EAProofSyntaxPatternSemantics
  EAProofSyntaxTree EAProofSyntaxHConstructors EAProofSyntaxTable EAProofSyntaxAtoms
  EAProofSyntaxTransformConstructors EAProofSyntaxTransformTables.
Set Implicit Arguments.
Open Scope N_scope.

Fixpoint eapt_lift (k : nat) t := match k with O => t | S j => ren_term S (eapt_lift j t) end.
Fixpoint eapt_exists (k : nat) C p :=
  match k with O => p | S j => bounded_exists C (eapt_exists j (ren_term S C) p) end.
Fixpoint eapt_exists_values (k : nat) (C : N) rho p : Prop :=
  match k with O => formula_denote rho p
  | S j => exists x, x <= C /\ eapt_exists_values j C (extend_valuation x rho) p end.

Lemma eapt_lift_language k t : term_wf TEA (eapt_lift k t) = term_wf TEA t.
Proof. induction k; cbn [eapt_lift]; rewrite ?term_wf_ren; auto. Qed.
Lemma eapt_imp_denote rho p q : formula_denote rho (Imp p q) <->
  (formula_denote rho p -> formula_denote rho q).
Proof. reflexivity. Qed.
Lemma eapt_exists_bounded k C p : bounded p -> bounded (eapt_exists k C p).
Proof. revert C. induction k; cbn [eapt_exists]; intros; auto using bounded_exists_bounded. Qed.
Lemma eapt_exists_language k C p : term_wf TEA C = true -> formula_wf TEA p = true ->
  formula_wf TEA (eapt_exists k C p) = true.
Proof. revert C. induction k; cbn [eapt_exists]; intros C HC Hp; [exact Hp|].
  apply bounded_exists_language; [exact HC|]. apply IHk; [now rewrite term_wf_ren|exact Hp]. Qed.
Lemma eapt_exists_denote rho k C p : bounded p ->
  (formula_denote rho (eapt_exists k C p) <-> eapt_exists_values k (term_denote rho C) rho p).
Proof.
  intro Hp. revert rho C. induction k; intros rho C; cbn [eapt_exists eapt_exists_values]; [reflexivity|].
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec, eapt_exists_bounded, Hp).
  setoid_rewrite IHk. setoid_rewrite term_denote_lift. reflexivity.
Qed.

Definition eapt_term_var_case R r d C x y := eapt_exists 1 C
  (And (eapt_pform eap_var_pattern zero zero (Var 0) (eapt_lift 1 x))
    (eapt_apply R (eapt_lift 1 r) (eapt_lift 1 d) (Var 0) (eapt_lift 1 y))).
Definition eapt_term_const_case C x y := eapt_exists 1 C
  (And (eapt_pform eapt_fn0_pattern zero zero (Var 0) (eapt_lift 1 x))
    (Eq (eapt_lift 1 y) (eapt_lift 1 x))).
Definition eapt_term_unary_case table C x y := eapt_exists 3 C
  (And (eapt_pform eapt_fn1_pattern (Var 1) zero (Var 2) (eapt_lift 3 x))
    (And (eapt_pform eapt_fn1_pattern (Var 0) zero (Var 2) (eapt_lift 3 y))
      (eapt_selected2 (eapt_lift 3 table) (eapt_lift 3 C) (Var 1) (Var 0)))).
Definition eapt_term_binary_case table C x y := eapt_exists 5 C
  (And (eapt_pform eapt_fn2_pattern (Var 3) (Var 1) (Var 4) (eapt_lift 5 x))
    (And (eapt_pform eapt_fn2_pattern (Var 2) (Var 0) (Var 4) (eapt_lift 5 y))
      (And (eapt_selected2 (eapt_lift 5 table) (eapt_lift 5 C) (Var 3) (Var 2))
        (eapt_selected2 (eapt_lift 5 table) (eapt_lift 5 C) (Var 1) (Var 0))))).

Definition eapt_term_step_formula R r d table C x y :=
  Or (eapt_term_var_case R r d C x y)
    (Or (eapt_term_const_case C x y)
      (Or (eapt_term_unary_case table C x y) (eapt_term_binary_case table C x y))).

Definition eapt_term_graph R r d x y :=
  let C := add x y in
  bounded_exists (exp2 (succ (eapt_square_term C)))
    (And (eapt_selected2 (Var 0) (eapt_lift 1 C) (eapt_lift 1 x) (eapt_lift 1 y))
      (bounded_forall (eapt_lift 1 C)
        (bounded_forall (eapt_lift 2 C)
          (Imp (eapt_selected2 (Var 2) (eapt_lift 3 C) (Var 1) (Var 0))
            (eapt_term_step_formula R (eapt_lift 3 r) (eapt_lift 3 d)
              (Var 2) (eapt_lift 3 C) (Var 1) (Var 0)))))).

Lemma eapt_pform_bounded p a b f c : bounded (eapt_pform p a b f c).
Proof. apply eap_pattern_bounded. Qed.
Lemma eapt_selected2_bounded table C x y : bounded (eapt_selected2 table C x y).
Proof. apply eap_selected_bounded. Qed.

Local Ltac eapt_term_bound := repeat first
  [apply eapt_pform_bounded | apply eapt_selected2_bounded
  | apply eapt_apply_bounded; assumption
  | apply eapt_exists_bounded | apply bounded_exists_bounded | apply bounded_forall_bounded
  | apply arithmetic_bounded_and | apply B_Imp | apply B_Not | apply B_Eq | apply B_Rel2].

Lemma eapt_term_var_bounded R r d C x y : bounded R -> bounded (eapt_term_var_case R r d C x y).
Proof. intro HR. unfold eapt_term_var_case. eapt_term_bound. Qed.
Lemma eapt_term_const_bounded C x y : bounded (eapt_term_const_case C x y).
Proof. unfold eapt_term_const_case. eapt_term_bound. Qed.
Lemma eapt_term_unary_bounded table C x y : bounded (eapt_term_unary_case table C x y).
Proof. unfold eapt_term_unary_case. eapt_term_bound. Qed.
Lemma eapt_term_binary_bounded table C x y : bounded (eapt_term_binary_case table C x y).
Proof. unfold eapt_term_binary_case. eapt_term_bound. Qed.
Lemma eapt_term_step_bounded R r d table C x y : bounded R ->
  bounded (eapt_term_step_formula R r d table C x y).
Proof. intro HR. unfold eapt_term_step_formula. repeat first [apply eapt_term_var_bounded; exact HR
  | apply eapt_term_const_bounded | apply eapt_term_unary_bounded | apply eapt_term_binary_bounded
  | apply B_Imp | apply B_Not]. Qed.
Theorem eapt_term_graph_bounded R r d x y : bounded R -> bounded (eapt_term_graph R r d x y).
Proof. intro HR. unfold eapt_term_graph. apply bounded_exists_bounded, arithmetic_bounded_and.
  - apply eapt_selected2_bounded.
  - apply bounded_forall_bounded, bounded_forall_bounded, B_Imp;
      [apply eapt_selected2_bounded|apply eapt_term_step_bounded, HR]. Qed.

Definition eapt_term_step R r d table C x y :=
  (exists n, n <= C /\ eapt_prel eap_var_pattern 0 0 n x /\ eapt_variable R r d n y) \/
  (exists f, f <= C /\ eapt_prel eapt_fn0_pattern 0 0 f x /\ y = x) \/
  (exists f, f <= C /\ exists a, a <= C /\ exists b, b <= C /\
    eapt_prel eapt_fn1_pattern a 0 f x /\ eapt_prel eapt_fn1_pattern b 0 f y /\
    bit_at table (N.to_nat (eapt_pair C a b)) = true) \/
  (exists f, f <= C /\ exists a, a <= C /\ exists b, b <= C /\
    exists u, u <= C /\ exists v, v <= C /\
    eapt_prel eapt_fn2_pattern a u f x /\ eapt_prel eapt_fn2_pattern b v f y /\
    bit_at table (N.to_nat (eapt_pair C a b)) = true /\
    bit_at table (N.to_nat (eapt_pair C u v)) = true).

Lemma eapt_term_var_denote rho R r d C x y : bounded R ->
  (formula_denote rho (eapt_term_var_case R r d C x y) <->
   exists n, n <= term_denote rho C /\
     eapt_prel eap_var_pattern 0 0 n (term_denote rho x) /\
     eapt_variable R (term_denote rho r) (term_denote rho d) n (term_denote rho y)).
Proof.
  intro HR. unfold eapt_term_var_case. rewrite eapt_exists_denote by eapt_term_bound.
  cbn [eapt_exists_values]. setoid_rewrite conjunction_denote at 1;
    try (apply bounded_formula_denote_dec; eapt_term_bound).
  setoid_rewrite eapt_pform_denote. setoid_rewrite eapt_apply_denote.
  cbn [eapt_lift term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift. reflexivity.
Qed.
Lemma eapt_term_const_denote rho C x y :
  formula_denote rho (eapt_term_const_case C x y) <->
  exists f, f <= term_denote rho C /\ eapt_prel eapt_fn0_pattern 0 0 f (term_denote rho x) /\
    term_denote rho y = term_denote rho x.
Proof.
  unfold eapt_term_const_case. rewrite eapt_exists_denote by eapt_term_bound.
  cbn [eapt_exists_values]. setoid_rewrite conjunction_denote at 1;
    try (apply bounded_formula_denote_dec; eapt_term_bound).
  setoid_rewrite eapt_pform_denote.
  cbn [eapt_lift formula_denote term_denote extend_valuation].
  repeat setoid_rewrite term_denote_lift. reflexivity.
Qed.
Lemma eapt_term_unary_denote rho table C x y :
  formula_denote rho (eapt_term_unary_case table C x y) <->
  exists f, f <= term_denote rho C /\ exists a, a <= term_denote rho C /\
    exists b, b <= term_denote rho C /\
    eapt_prel eapt_fn1_pattern a 0 f (term_denote rho x) /\
    eapt_prel eapt_fn1_pattern b 0 f (term_denote rho y) /\
    bit_at (term_denote rho table) (N.to_nat (eapt_pair (term_denote rho C) a b)) = true.
Proof.
  unfold eapt_term_unary_case. rewrite eapt_exists_denote by eapt_term_bound.
  cbn [eapt_exists_values]. do 2 (setoid_rewrite conjunction_denote at 1;
    try (apply bounded_formula_denote_dec; eapt_term_bound)).
  setoid_rewrite eapt_pform_denote. setoid_rewrite eapt_selected2_denote.
  cbn [eapt_lift term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift. reflexivity.
Qed.
Lemma eapt_term_binary_denote rho table C x y :
  formula_denote rho (eapt_term_binary_case table C x y) <->
  exists f, f <= term_denote rho C /\ exists a, a <= term_denote rho C /\
    exists b, b <= term_denote rho C /\ exists u, u <= term_denote rho C /\
    exists v, v <= term_denote rho C /\
    eapt_prel eapt_fn2_pattern a u f (term_denote rho x) /\
    eapt_prel eapt_fn2_pattern b v f (term_denote rho y) /\
    bit_at (term_denote rho table) (N.to_nat (eapt_pair (term_denote rho C) a b)) = true /\
    bit_at (term_denote rho table) (N.to_nat (eapt_pair (term_denote rho C) u v)) = true.
Proof.
  unfold eapt_term_binary_case. rewrite eapt_exists_denote by eapt_term_bound.
  cbn [eapt_exists_values]. do 3 (setoid_rewrite conjunction_denote at 1;
    try (apply bounded_formula_denote_dec; eapt_term_bound)).
  setoid_rewrite eapt_pform_denote. setoid_rewrite eapt_selected2_denote.
  cbn [eapt_lift term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift. reflexivity.
Qed.

Lemma eapt_term_step_denote rho R r d table C x y : bounded R ->
  (formula_denote rho (eapt_term_step_formula R r d table C x y) <->
   eapt_term_step R (term_denote rho r) (term_denote rho d) (term_denote rho table)
     (term_denote rho C) (term_denote rho x) (term_denote rho y)).
Proof.
  intro HR. unfold eapt_term_step_formula. repeat rewrite eap_disjunction_denote by
    (apply bounded_formula_denote_dec; first [apply eapt_term_var_bounded, HR
      |apply eapt_term_const_bounded|apply eapt_term_unary_bounded]).
  rewrite eapt_term_var_denote by exact HR.
  rewrite eapt_term_const_denote, eapt_term_unary_denote, eapt_term_binary_denote. reflexivity.
Qed.

Definition eapt_term_diagram R r d x y := exists table,
  table <= 2 ^ N.succ (eapt_square (x+y)) /\
  bit_at table (N.to_nat (eapt_pair (x+y) x y)) = true /\
  forall a b, a <= x+y -> b <= x+y ->
    bit_at table (N.to_nat (eapt_pair (x+y) a b)) = true -> eapt_term_step R r d table (x+y) a b.

Theorem eapt_term_graph_denote rho R r d x y : bounded R ->
  (formula_denote rho (eapt_term_graph R r d x y) <->
    eapt_term_diagram R (term_denote rho r) (term_denote rho d)
      (term_denote rho x) (term_denote rho y)).
Proof.
  intro HR. unfold eapt_term_graph.
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec;
    apply arithmetic_bounded_and; [apply eapt_selected2_bounded|apply bounded_forall_bounded,
    bounded_forall_bounded, B_Imp; [apply eapt_selected2_bounded|apply eapt_term_step_bounded, HR]]).
  setoid_rewrite conjunction_denote at 1;
    try (apply bounded_formula_denote_dec; first [apply eapt_selected2_bounded
      |apply bounded_forall_bounded, bounded_forall_bounded, B_Imp;
        [apply eapt_selected2_bounded|apply eapt_term_step_bounded, HR]]).
  do 2 (setoid_rewrite bounded_forall_denote). setoid_rewrite eapt_imp_denote.
  setoid_rewrite eapt_selected2_denote. setoid_rewrite eapt_term_step_denote;
    try exact HR.
  cbn [eapt_lift term_denote extend_valuation eapt_square_term add mul succ exp2 arithmetic_fn1 arithmetic_fn2].
  repeat setoid_rewrite term_denote_lift. unfold eapt_term_diagram, eapt_square.
  split.
  - intros [table [Ht [Hs H]]]. exists table. split; [exact Ht|]. split; [exact Hs|].
    intros a b Ha Hb. apply H; assumption.
  - intros [table [Ht [Hs H]]]. exists table. split; [exact Ht|]. split; [exact Hs|].
    intros a Ha b Hb. apply H; assumption.
Qed.

Print Assumptions eapt_term_step_denote.
Print Assumptions eapt_term_graph_denote.
