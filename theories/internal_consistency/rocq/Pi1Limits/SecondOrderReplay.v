(** A syntactic, constructive Pi02 readback for classical second-order
    arithmetic. Only rejection of individual false numerical answers is
    needed. In particular no reflection schema is added to the source. *)
From Stdlib Require Import Arith.PeanoNat Lists.List NArith.NArith Bool.Bool.
From FOL.Completeness Require Import TarskiCompleteness.
From Pi1Limits Require RelativeFOL RelativeR NumericTransfer SecondOrderNumbers SecondOrderAxioms.
Import SecondOrderNumbers.
Unset Implicit Arguments.
Local Open Scope nat_scope.
#[local] Existing Instance functions.
#[local] Existing Instance predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.

Definition proof (p : form) := exists G,
  List.Forall SecondOrderAxioms.axiom G /\
  @FragmentND.prv functions predicates Core.falsity_on Core.class G p.
Lemma replay B check p (d : proof p) v : reads B check v p.
Proof.
  destruct d as (G & axioms & deduction).
  apply (RelativeFOL.sound value (model B check) B (all_stable B check) G p deduction v).
  intros q member. apply SecondOrderAxioms.sound. rewrite List.Forall_forall in axioms. now apply axioms.
Qed.
Fixpoint numeral n : term := match n with 0 => z | S i => s (numeral i) end.
Lemma value_of B check rho n :
  RelativeFOL.eval value (model B check) B rho (numeral n) = num n.
Proof.
  induction n; [reflexivity|].
  change (num (S (project (RelativeFOL.eval value (model B check) B rho (numeral n)))) = num (S n)).
  now rewrite IHn.
Qed.
Definition pattern a b c d (p : form) := Core.subst_form
  (fun i => match i with 0 => numeral d | 1 => numeral c | 2 => numeral b | 3 => numeral a
                 | S (S (S (S j))) => var j end) p.
Lemma instance_at B check rho a b c d p :
  reads B check rho (pattern a b c d p) <->
  reads B check (push (num d) (push (num c) (push (num b) (push (num a) rho)))) p.
Proof.
  unfold pattern, reads. rewrite RelativeFOL.subst. apply RelativeFOL.ext.
  intros [|[|[|[|j]]]]; try apply value_of; reflexivity.
Qed.
Definition rejects (check : test) (p : form) := forall a b c d,
  check a b c d = false -> proof (neg (pattern a b c d p)).
Definition two_inputs (p : form) := all_num (all_num (ex_num (ex_num p))).
Definition three_inputs (p : form) := all_num (all_num (all_num (ex_num p))).

Theorem two_witnesses check p (reject : rejects check p) (d : proof (two_inputs p)) a b :
  exists c w, check a b c w = true.
Proof.
  set (B := exists c w, check a b c w = true).
  set (rho := fun _ : nat => num 0).
  pose (all := replay B check _ d rho).
  pose (second := proj1 (numbers B check _ _) all a).
  pose (answers := proj1 (numbers B check _ _) second b).
  apply (proj1 (exists_number B check _ _) answers). intros [c inner].
  apply (proj1 (exists_number B check _ _) inner). intros [w seen].
  destruct (check a b c w) eqn:ok; [now exists c, w|].
  apply (replay B check _ (reject a b c w ok) rho).
  apply (proj2 (instance_at B check rho a b c w p)); exact seen.
Qed.
Theorem one_witness check p (reject : rejects check p) (d : proof (three_inputs p)) a b c :
  exists w, check a b c w = true.
Proof.
  set (B := exists w, check a b c w = true).
  set (rho := fun _ : nat => num 0).
  pose (all := replay B check _ d rho).
  pose (second := proj1 (numbers B check _ _) all a).
  pose (third := proj1 (numbers B check _ _) second b).
  pose (answers := proj1 (numbers B check _ _) third c).
  apply (proj1 (exists_number B check _ _) answers). intros [w seen].
  destruct (check a b c w) eqn:ok; [now exists w|].
  apply (replay B check _ (reject a b c w ok) rho).
  apply (proj2 (instance_at B check rho a b c w p)); exact seen.
Qed.

Definition forward two : test := fun i s n o =>
  NumericTransfer.forward_test two (N.of_nat i) (N.of_nat s) n (N.of_nat o).
Definition backward : test := fun i n w o =>
  NumericTransfer.reverse_test (N.of_nat i) n w (N.of_nat o).
Theorem compiler two p (reject : rejects (forward two) p) (d : proof (two_inputs p)) :
  NumericTransfer.total two.
Proof.
  intros i s. destruct (two_witnesses (forward two) p reject d (N.to_nat i) (N.to_nat s))
    as (n & out & ok). exists n, (N.of_nat out).
  unfold forward in ok. now rewrite !N2Nat.id in ok.
Qed.
Theorem readback p (reject : rejects backward p) (d : proof (three_inputs p)) :
  forall phi, Hw.Theories.pi1_pred_sentenceb phi = true -> forall m b,
  CutTransfer.Transfer.closed_at (CutTransfer.Transfer.classifier phi m b) ->
  Hw.Theories.Provable Hw.Theories.TEA (Hw.EAInterpretation.ea_superexp_translation phi).
Proof.
  apply NumericTransfer.reverse_exact. intros i n w.
  destruct (one_witness backward p reject d (N.to_nat i) n w) as [out ok].
  exists (N.of_nat out). unfold backward in ok. now rewrite N2Nat.id in ok.
Qed.
Print Assumptions two_witnesses.
Print Assumptions one_witness.
Print Assumptions compiler.
Print Assumptions readback.
