(** Exact full-NAT laws in arbitrary models of the unchanged H theory.
    These compact semantic records are supplied by direct Rocq proofs. The
    formula definitions below remain available for literal output checking. *)
From Stdlib Require Import Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidScopedSemantics HFullNatGraphs HNativeFullNatSyntax.
Import ListNotations.
Unset Implicit Arguments.

Definition hfg_nat_formula a := instantiate1 h_nat_template a.

Theorem hfg_nat_formula_denote M (classic : h_classical) rho a :
  hs_formula_denote M rho (hfg_nat_formula a) <-> hss_nat M (hs_term_denote M rho a).
Proof.
  unfold hfg_nat_formula. rewrite hss_instantiate1_denote, (hss_nat_template_denote M classic).
  cbn [slots1 hs_term_denote]. reflexivity.
Qed.

Definition hfg_add_naturals_statement :=
  Imp (h_full_nat_add_formula (Var 0) (Var 1) (Var 2))
    (And (hfg_nat_formula (Var 0)) (And (hfg_nat_formula (Var 1)) (hfg_nat_formula (Var 2)))).
Definition hfg_mul_naturals_statement :=
  Imp (h_full_nat_mul_formula (Var 0) (Var 1) (Var 2))
    (And (hfg_nat_formula (Var 0)) (And (hfg_nat_formula (Var 1)) (hfg_nat_formula (Var 2)))).
Definition hfg_exp_naturals_statement :=
  Imp (h_full_nat_exp_formula (Var 0) (Var 1))
    (And (hfg_nat_formula (Var 0)) (hfg_nat_formula (Var 1))).

Definition hfg_add_zero_statement :=
  Imp (hfg_nat_formula (Var 0)) (Imp (empty (Var 1))
    (Iff (h_full_nat_add_formula (Var 0) (Var 1) (Var 2)) (Eq (Var 2) (Var 0)))).
Definition hfg_add_successor_statement :=
  Imp (successor (Var 1) (Var 2))
    (Iff (h_full_nat_add_formula (Var 0) (Var 2) (Var 3))
      (Ex (And (h_full_nat_add_formula (Var 1) (Var 2) (Var 0)) (successor (Var 0) (Var 4))))).
Definition hfg_add_bounds_statement :=
  Imp (h_full_nat_add_formula (Var 0) (Var 1) (Var 2))
    (And (subset (Var 0) (Var 2)) (subset (Var 1) (Var 2))).
Definition hfg_mul_zero_statement :=
  Imp (hfg_nat_formula (Var 0)) (Imp (empty (Var 1))
    (Iff (h_full_nat_mul_formula (Var 0) (Var 1) (Var 2)) (empty (Var 2)))).
Definition hfg_mul_successor_statement :=
  Imp (successor (Var 1) (Var 2))
    (Iff (h_full_nat_mul_formula (Var 0) (Var 2) (Var 3))
      (Ex (And (h_full_nat_mul_formula (Var 1) (Var 2) (Var 0))
        (h_full_nat_add_formula (Var 0) (Var 1) (Var 4))))).
Definition hfg_exp_zero_statement :=
  Imp (empty (Var 0))
    (Iff (h_full_nat_exp_formula (Var 0) (Var 1)) (h_full_nat_one_formula (Var 1))).
Definition hfg_exp_successor_statement :=
  Imp (successor (Var 0) (Var 1))
    (Iff (h_full_nat_exp_formula (Var 1) (Var 2))
      (Ex (And (h_full_nat_exp_formula (Var 1) (Var 0))
        (h_full_nat_add_formula (Var 0) (Var 0) (Var 3))))).

Record hfg_add_laws : Prop := {
  hfg_add_zero_law : forall M, hs_model M -> forall a b c,
    hss_nat M a -> hss_empty M b ->
    (hfg_add M a b c <-> hs_equality M c a);
  hfg_add_successor_law : forall M, hs_model M -> forall a n b c,
    hss_successor M n b ->
    (hfg_add M a b c <-> exists r, hfg_add M a n r /\ hss_successor M r c);
  hfg_add_bounds_law : forall M, hs_model M -> forall a b c,
    hfg_add M a b c -> hss_subset M a c /\ hss_subset M b c
}.
Record hfg_mul_laws : Prop := {
  hfg_mul_zero_law : forall M, hs_model M -> forall a b c,
    hss_nat M a -> hss_empty M b -> (hfg_mul M a b c <-> hss_empty M c);
  hfg_mul_successor_law : forall M, hs_model M -> forall a n b c,
    hss_successor M n b ->
    (hfg_mul M a b c <-> exists r, hfg_mul M a n r /\ hfg_add M r a c)
}.
Record hfg_exp_laws : Prop := {
  hfg_exp_zero_law : forall M, hs_model M -> forall b c,
    hss_empty M b -> (hfg_exp M b c <-> hfg_one M c);
  hfg_exp_successor_law : forall M, hs_model M -> forall n b c,
    hss_successor M n b ->
    (hfg_exp M b c <-> exists r, hfg_exp M n r /\ hfg_add M r r c)
}.

Theorem hfg_add_naturals M (classic : h_classical) (HM : hs_model M) a b c :
  hfg_add M a b c -> hss_nat M a /\ hss_nat M b /\ hss_nat M c.
Proof. exact (hns_full_add_naturals M classic HM a b c). Qed.
Theorem hfg_mul_naturals M (classic : h_classical) (HM : hs_model M) a b c :
  hfg_mul M a b c -> hss_nat M a /\ hss_nat M b /\ hss_nat M c.
Proof. exact (hns_full_mul_naturals M classic HM a b c). Qed.
Theorem hfg_exp_naturals M (classic : h_classical) (HM : hs_model M) a b :
  hfg_exp M a b -> hss_nat M a /\ hss_nat M b.
Proof. exact (hns_full_exp_naturals M classic HM a b). Qed.

Theorem hfg_add_zero M (classic : h_classical) (laws : hfg_add_laws)
  (HM : hs_model M) a b c : hss_nat M a -> hss_empty M b ->
  (hfg_add M a b c <-> hs_equality M c a).
Proof. exact (hfg_add_zero_law laws M HM a b c). Qed.
Theorem hfg_add_successor M (classic : h_classical) (laws : hfg_add_laws)
  (HM : hs_model M) a n b c : hss_successor M n b ->
  (hfg_add M a b c <-> exists r, hfg_add M a n r /\ hss_successor M r c).
Proof. exact (hfg_add_successor_law laws M HM a n b c). Qed.
Theorem hfg_add_bounds M (classic : h_classical) (laws : hfg_add_laws)
  (HM : hs_model M) a b c : hfg_add M a b c -> hss_subset M a c /\ hss_subset M b c.
Proof. exact (hfg_add_bounds_law laws M HM a b c). Qed.
Theorem hfg_mul_zero M (classic : h_classical) (laws : hfg_mul_laws)
  (HM : hs_model M) a b c : hss_nat M a -> hss_empty M b ->
  (hfg_mul M a b c <-> hss_empty M c).
Proof. exact (hfg_mul_zero_law laws M HM a b c). Qed.
Theorem hfg_mul_successor M (classic : h_classical) (laws : hfg_mul_laws)
  (HM : hs_model M) a n b c : hss_successor M n b ->
  (hfg_mul M a b c <-> exists r, hfg_mul M a n r /\ hfg_add M r a c).
Proof. exact (hfg_mul_successor_law laws M HM a n b c). Qed.
Theorem hfg_exp_zero M (classic : h_classical) (laws : hfg_exp_laws)
  (HM : hs_model M) b c : hss_empty M b -> (hfg_exp M b c <-> hfg_one M c).
Proof. exact (hfg_exp_zero_law laws M HM b c). Qed.
Theorem hfg_exp_successor M (classic : h_classical) (laws : hfg_exp_laws)
  (HM : hs_model M) n b c : hss_successor M n b ->
  (hfg_exp M b c <-> exists r, hfg_exp M n r /\ hfg_add M r r c).
Proof. exact (hfg_exp_successor_law laws M HM n b c). Qed.

Print Assumptions hfg_add_naturals.
Print Assumptions hfg_mul_naturals.
Print Assumptions hfg_exp_naturals.
Print Assumptions hfg_add_zero.
Print Assumptions hfg_add_successor.
Print Assumptions hfg_add_bounds.
Print Assumptions hfg_mul_zero.
Print Assumptions hfg_mul_successor.
Print Assumptions hfg_exp_zero.
Print Assumptions hfg_exp_successor.
