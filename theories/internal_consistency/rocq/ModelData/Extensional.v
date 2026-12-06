(** Extensionality of the chosen membership columns. The supplementary table
    condition is antisymmetry of the existing subset relation. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From Hw Require Syntax Theories.
From AppendixA Require FiniteCodes.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From TableHierarchy Require Import Check Sequent Rules.
From TableHierarchy Require Language.
From ModelData Require Auxiliary HierarchySeed.
From ModelPacking Require Reflection.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Module L := TableHierarchy.Language.

Definition antisym := each [0;1] (given [Check.sub 0 1; Check.sub 1 0] (same 0 1)).
Definition validator := expand antisym.
Theorem validated k : Validation.holds (Auxiliary.fields k) validator.
Proof.
  apply (proj2 (HierarchySeed.read_query k antisym _ (HierarchySeed.seed_ready k))).
  intros a _ b _. change (FiniteCodes.subset a b -> FiniteCodes.subset b a -> a = b).
  intros ab ba. apply Nat.bits_inj; intro x.
  specialize (ab x); specialize (ba x); unfold FiniteCodes.member in ab,ba.
  destruct (Nat.testbit a x), (Nat.testbit b x); intuition congruence.
Qed.
Theorem checked k : proves (Auxiliary.fields k) validator.
Proof. exact (proj1 (Reflection.ground _ (HierarchySeed.bounded_query antisym) _) (validated k)). Qed.

Definition claim := H.All (H.All (Theories.extensionality_formula (H.Var 0) (H.Var 1))).
Local Definition iffH p q := L.conjH (arr p q) (arr q p).
Local Definition columns := every 82 (iffH (mem 82 81) (mem 82 80)).
Local Definition conclusion := every 80 (every 81 (iffH (same 81 80) columns)).
Lemma literal : L.sentence claim = expand conclusion.
Proof. reflexivity. Qed.

Local Lemma clause H p (listed : In p clauses) (all : seq H Check.validator) : says H p.
Proof.
  unfold Check.validator in all. revert listed all. generalize clauses.
  induction l as [|a l ih]; [intros []|]. intros [<-|later] d.
  - exact (leftp _ _ _ d).
  - apply ih; [exact later|exact (rightp _ _ _ d)].
Qed.
Local Lemma symmetric H i j (eq : says H (same i j)) : says H (same j i).
Proof. intros n e; apply eq_sym_rule,eq. Qed.

Local Ltac member_of := first [left; reflexivity | right; member_of].
Local Ltac assumption_at := apply Sequent.hyp; member_of.
Local Ltac spec_at H i j rule :=
  let bound := constr:(Sequent.hyp H (Rules.small j) ltac:(member_of)) in
  constr:(Rules.read H i j _ rule bound eq_refl eq_refl).
Local Ltac specialize2 H x y rule :=
  let one := spec_at H 0 x rule in spec_at H 1 y one.

Local Definition assumptions := [expand columns; small 81; small 80; validator; Check.validator].

Local Ltac subset_proof x y project :=
  apply dne;
  match goal with |- seq ?ctx Bot =>
    let bank := constr:(Sequent.hyp ctx Check.validator ltac:(member_of)) in
    let total := constr:(clause ctx bad_total ltac:(member_of) bank) in
    let exists_bad := specialize2 ctx x y total in
    apply (Rules.open_some ctx 2 83 (bad x y 2) bottom exists_bad eq_refl eq_refl eq_refl eq_refl)
  end;
  match goal with |- says ?ctx bottom =>
    let bank := constr:(Sequent.hyp ctx Check.validator ltac:(member_of)) in
    let no := constr:(clause ctx sub_no ltac:(member_of) bank) in
    let two := specialize2 ctx x y no in
    let three := spec_at ctx 2 83 two in
    let absent := constr:(Sequent.hyp ctx (expand (Check.no (Check.sub x y))) ltac:(member_of)) in
    let bad_row := constr:(Sequent.hyp ctx (expand (bad x y 83)) ltac:(member_of)) in
    let bits := constr:(mp ctx _ _ (mp ctx _ _ three absent) bad_row) in
    let cols := constr:(Sequent.hyp ctx (expand columns) ltac:(member_of)) in
    let at_bad := spec_at ctx 82 83 cols in
    let forward := constr:(project ctx _ _ at_bad) in
    exact (mp ctx _ _ (rightp ctx _ _ bits) (mp ctx _ _ forward (leftp ctx _ _ bits)))
  end.

Local Lemma subset_lr : says assumptions (Check.sub 81 80).
Proof. subset_proof 81 80 Rules.hleft. Qed.
Local Lemma subset_rl : says assumptions (Check.sub 80 81).
Proof. subset_proof 80 81 Rules.hright. Qed.

Local Lemma sequent : seq [validator; Check.validator] (L.sentence claim).
Proof.
  rewrite literal. apply Rules.intro_all; [reflexivity|]. apply Rules.intro_all; [reflexivity|].
  apply Rules.hpair.
  - apply impI, Rules.intro_all; [reflexivity|]. apply Rules.hpair.
    + apply impI. eapply Rules.replace_member; [assumption_at|assumption_at].
    + apply impI. apply (Rules.replace_member _ 82 80 81); [apply symmetric|]; assumption_at.
  - apply impI. change (says assumptions (same 81 80)).
    assert (rule : says assumptions antisym) by assumption_at.
    let both := specialize2 assumptions 81 80 rule in
    exact (mp _ _ _ (mp _ _ _ both subset_lr) subset_rl).
Qed.

Theorem from_checked {n} G (env : nat -> term n)
    (bank : derives G (fm env Check.validator)) (anti : derives G (fm env validator)) :
  derives G (fm env (L.sentence claim)).
Proof.
  pose proof (impI [] Check.validator _ (impI [Check.validator] validator _ sequent) n env) as d.
  eapply implication_elim; [|exact anti]. eapply implication_elim; [|exact bank].
  eapply weakening; [exact d|]. intros A [].
Qed.

Print Assumptions validated.
Print Assumptions checked.
Print Assumptions literal.
Print Assumptions from_checked.
