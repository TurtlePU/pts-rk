(** Binder-aware transformation diagrams for H formula shapes.  Atomic
    arguments use the raw-term graph, so replacement terms need not already
    belong to H.  A separate root guard retains exact source H well-formedness. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BitAccess ArithmeticGraphs ArithmeticSemantics TraceFormulas
  EAProofSyntaxAtoms EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofSyntaxH EAProofSyntaxTable
  EAProofSyntaxTransformConstructors EAProofSyntaxTransformTables EAProofSyntaxTransformTerm.
Set Implicit Arguments.
Open Scope N_scope.

Definition eapt_formula_child (terms : bool) R r d table C x y :=
  if terms then eapt_term_graph R r d x y else eapt_selected3 table C d x y.
Definition eapt_formula_binary_case terms p R r d table C x y := eapt_exists 4 C
  (And (eapt_pform p (Var 3) (Var 1) zero (eapt_lift 4 x))
    (And (eapt_pform p (Var 2) (Var 0) zero (eapt_lift 4 y))
      (And (eapt_formula_child terms R (eapt_lift 4 r) (eapt_lift 4 d)
              (eapt_lift 4 table) (eapt_lift 4 C) (Var 3) (Var 2))
        (eapt_formula_child terms R (eapt_lift 4 r) (eapt_lift 4 d)
              (eapt_lift 4 table) (eapt_lift 4 C) (Var 1) (Var 0))))).
Definition eapt_next_depth (binder : bool) d := if binder then succ d else d.
Definition eapt_formula_unary_case binder p table C d x y := eapt_exists 2 C
  (And (eapt_pform p (Var 1) zero zero (eapt_lift 2 x))
    (And (eapt_pform p (Var 0) zero zero (eapt_lift 2 y))
      (And (le (eapt_next_depth binder (eapt_lift 2 d)) (eapt_lift 2 C))
        (eapt_selected3 (eapt_lift 2 table) (eapt_lift 2 C)
          (eapt_next_depth binder (eapt_lift 2 d)) (Var 1) (Var 0))))).
Definition eapt_formula_step_formula R r d table C x y :=
  Or (eapt_formula_binary_case true eap_eq_pattern R r d table C x y)
    (Or (eapt_formula_binary_case true eap_mem_pattern R r d table C x y)
      (Or (eapt_formula_binary_case false eap_imp_pattern R r d table C x y)
        (Or (eapt_formula_unary_case false eap_not_pattern table C d x y)
          (eapt_formula_unary_case true eap_all_pattern table C d x y)))).

Definition eapt_formula_diagram_formula R r d x y :=
  let C := add (add d x) y in
  bounded_exists (exp2 (succ (eapt_cube_term C)))
    (And (eapt_selected3 (Var 0) (eapt_lift 1 C) (eapt_lift 1 d) (eapt_lift 1 x) (eapt_lift 1 y))
      (bounded_forall (eapt_lift 1 C)
        (bounded_forall (eapt_lift 2 C)
          (bounded_forall (eapt_lift 3 C)
            (Imp (eapt_selected3 (Var 3) (eapt_lift 4 C) (Var 2) (Var 1) (Var 0))
              (eapt_formula_step_formula R (eapt_lift 4 r) (Var 2)
                (Var 3) (eapt_lift 4 C) (Var 1) (Var 0))))))).
Definition eapt_formula_graph R r d x y :=
  And (eap_h_formula_graph x) (eapt_formula_diagram_formula R r d x y).

Lemma eapt_selected3_bounded table C d x y : bounded (eapt_selected3 table C d x y).
Proof. apply eap_selected_bounded. Qed.
Lemma eapt_formula_child_bounded terms R r d table C x y : bounded R ->
  bounded (eapt_formula_child terms R r d table C x y).
Proof. intro HR. destruct terms; [apply eapt_term_graph_bounded, HR|apply eapt_selected3_bounded]. Qed.
Lemma eapt_formula_binary_bounded terms p R r d table C x y : bounded R ->
  bounded (eapt_formula_binary_case terms p R r d table C x y).
Proof.
  intro HR. apply eapt_exists_bounded. repeat apply arithmetic_bounded_and;
    first [apply eapt_pform_bounded|apply eapt_formula_child_bounded, HR].
Qed.
Lemma eapt_formula_unary_bounded binder p table C d x y :
  bounded (eapt_formula_unary_case binder p table C d x y).
Proof. apply eapt_exists_bounded. repeat apply arithmetic_bounded_and;
  first [apply eapt_pform_bounded|apply B_Rel2|apply eapt_selected3_bounded]. Qed.
Lemma eapt_formula_step_bounded R r d table C x y : bounded R ->
  bounded (eapt_formula_step_formula R r d table C x y).
Proof. intro HR. unfold eapt_formula_step_formula. repeat first
  [apply eapt_formula_binary_bounded, HR|apply eapt_formula_unary_bounded|apply B_Imp|apply B_Not]. Qed.
Lemma eapt_formula_diagram_bounded R r d x y : bounded R ->
  bounded (eapt_formula_diagram_formula R r d x y).
Proof. intro HR. apply bounded_exists_bounded, arithmetic_bounded_and;
  [apply eapt_selected3_bounded|]. apply bounded_forall_bounded, bounded_forall_bounded,
  bounded_forall_bounded, B_Imp; [apply eapt_selected3_bounded|apply eapt_formula_step_bounded, HR]. Qed.
Theorem eapt_formula_graph_bounded R r d x y : bounded R -> bounded (eapt_formula_graph R r d x y).
Proof. intro HR. apply arithmetic_bounded_and;
  [apply eap_h_diagram_bounded|apply eapt_formula_diagram_bounded, HR]. Qed.

Definition eapt_formula_child_relation (terms : bool) R r d table C x y :=
  if terms then eapt_term_diagram R r d x y else bit_at table (N.to_nat (eapt_triple C d x y)) = true.
Definition eapt_formula_binary_step terms p R r d table C x y :=
  exists a, a <= C /\ exists b, b <= C /\ exists u, u <= C /\ exists v, v <= C /\
  eapt_prel p a u 0 x /\ eapt_prel p b v 0 y /\
  eapt_formula_child_relation terms R r d table C a b /\
  eapt_formula_child_relation terms R r d table C u v.
Definition eapt_next_value (binder : bool) (d : N) := if binder then N.succ d else d.
Definition eapt_formula_unary_step binder p table C d x y :=
  exists a, a <= C /\ exists b, b <= C /\
  eapt_prel p a 0 0 x /\ eapt_prel p b 0 0 y /\ eapt_next_value binder d <= C /\
  bit_at table (N.to_nat (eapt_triple C (eapt_next_value binder d) a b)) = true.
Definition eapt_formula_step R r d table C x y :=
  eapt_formula_binary_step true eap_eq_pattern R r d table C x y \/
  eapt_formula_binary_step true eap_mem_pattern R r d table C x y \/
  eapt_formula_binary_step false eap_imp_pattern R r d table C x y \/
  eapt_formula_unary_step false eap_not_pattern table C d x y \/
  eapt_formula_unary_step true eap_all_pattern table C d x y.

Lemma eapt_formula_child_denote rho terms R r d table C x y : bounded R ->
  (formula_denote rho (eapt_formula_child terms R r d table C x y) <->
  eapt_formula_child_relation terms R (term_denote rho r) (term_denote rho d)
    (term_denote rho table) (term_denote rho C) (term_denote rho x) (term_denote rho y)).
Proof. intro HR. destruct terms;
  [apply eapt_term_graph_denote, HR|apply eapt_selected3_denote]. Qed.

Local Ltac eapt_formula_bound := repeat first
  [apply eapt_pform_bounded|apply eapt_selected3_bounded|apply eapt_formula_child_bounded; assumption
  |apply eapt_exists_bounded|apply arithmetic_bounded_and|apply B_Rel2].

Lemma eapt_formula_binary_denote rho terms p R r d table C x y : bounded R ->
  (formula_denote rho (eapt_formula_binary_case terms p R r d table C x y) <->
   eapt_formula_binary_step terms p R (term_denote rho r) (term_denote rho d)
     (term_denote rho table) (term_denote rho C) (term_denote rho x) (term_denote rho y)).
Proof.
  intro HR. unfold eapt_formula_binary_case. rewrite eapt_exists_denote by eapt_formula_bound.
  cbn [eapt_exists_values]. do 3 (setoid_rewrite conjunction_denote at 1;
    try (apply bounded_formula_denote_dec; eapt_formula_bound)).
  setoid_rewrite eapt_pform_denote. setoid_rewrite eapt_formula_child_denote; try exact HR.
  cbn [eapt_lift term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift. reflexivity.
Qed.
Lemma eapt_formula_unary_denote rho binder p table C d x y :
  formula_denote rho (eapt_formula_unary_case binder p table C d x y) <->
  eapt_formula_unary_step binder p (term_denote rho table) (term_denote rho C)
    (term_denote rho d) (term_denote rho x) (term_denote rho y).
Proof.
  unfold eapt_formula_unary_case. rewrite eapt_exists_denote by eapt_formula_bound.
  cbn [eapt_exists_values]. do 3 (setoid_rewrite conjunction_denote at 1;
    try (apply bounded_formula_denote_dec; eapt_formula_bound)).
  setoid_rewrite eapt_pform_denote. setoid_rewrite eapt_selected3_denote.
  destruct binder; cbn [eapt_lift eapt_next_depth eapt_next_value formula_denote
    term_denote extend_valuation le Nat.eqb succ arithmetic_fn1];
    repeat setoid_rewrite term_denote_lift; reflexivity.
Qed.

Lemma eapt_formula_step_denote rho R r d table C x y : bounded R ->
  (formula_denote rho (eapt_formula_step_formula R r d table C x y) <->
    eapt_formula_step R (term_denote rho r) (term_denote rho d) (term_denote rho table)
      (term_denote rho C) (term_denote rho x) (term_denote rho y)).
Proof.
  intro HR. unfold eapt_formula_step_formula. repeat rewrite eap_disjunction_denote by
    (apply bounded_formula_denote_dec; first [apply eapt_formula_binary_bounded, HR|apply eapt_formula_unary_bounded]).
  rewrite !eapt_formula_binary_denote by exact HR. rewrite !eapt_formula_unary_denote. reflexivity.
Qed.

Definition eapt_formula_diagram R r d x y := exists table,
  table <= 2 ^ N.succ (eapt_cube (d+x+y)) /\
  bit_at table (N.to_nat (eapt_triple (d+x+y) d x y)) = true /\
  forall k a b, k <= d+x+y -> a <= d+x+y -> b <= d+x+y ->
    bit_at table (N.to_nat (eapt_triple (d+x+y) k a b)) = true ->
    eapt_formula_step R r k table (d+x+y) a b.

Theorem eapt_formula_diagram_denote rho R r d x y : bounded R ->
  (formula_denote rho (eapt_formula_diagram_formula R r d x y) <->
    eapt_formula_diagram R (term_denote rho r) (term_denote rho d)
      (term_denote rho x) (term_denote rho y)).
Proof.
  intro HR. unfold eapt_formula_diagram_formula.
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec;
    apply arithmetic_bounded_and; [apply eapt_selected3_bounded|apply bounded_forall_bounded,
      bounded_forall_bounded, bounded_forall_bounded, B_Imp;
      [apply eapt_selected3_bounded|apply eapt_formula_step_bounded, HR]]).
  setoid_rewrite conjunction_denote at 1;
    try (apply bounded_formula_denote_dec; first [apply eapt_selected3_bounded
      |apply bounded_forall_bounded, bounded_forall_bounded, bounded_forall_bounded, B_Imp;
        [apply eapt_selected3_bounded|apply eapt_formula_step_bounded, HR]]).
  do 3 (setoid_rewrite bounded_forall_denote). setoid_rewrite eapt_imp_denote.
  setoid_rewrite eapt_selected3_denote. setoid_rewrite eapt_formula_step_denote; try exact HR.
  cbn [eapt_lift term_denote extend_valuation eapt_cube_term eapt_square_term add mul succ exp2 arithmetic_fn1 arithmetic_fn2].
  repeat setoid_rewrite term_denote_lift. unfold eapt_formula_diagram, eapt_cube, eapt_square. split.
  - intros [table [Ht [Hroot HC]]]. exists table. split; [exact Ht|]. split; [exact Hroot|].
    intros k a b Hk Ha Hb. apply HC; assumption.
  - intros [table [Ht [Hroot HC]]]. exists table. split; [exact Ht|]. split; [exact Hroot|].
    intros k Hk a Ha b Hb. apply HC; assumption.
Qed.

Print Assumptions eapt_formula_step_denote.
Print Assumptions eapt_formula_diagram_denote.
