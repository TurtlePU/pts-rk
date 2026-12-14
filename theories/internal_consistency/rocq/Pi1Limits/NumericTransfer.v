(** Arithmetic normal forms for the compiler and arbitrary-certificate readback.
    All the universal inputs and existential outputs here are numbers. Invalid
    inputs have a decidable vacuous answer. No reflection or Markov principle
    enters the two equivalences. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool NArith.NArith.
From Hw Require Import Theories Hilbert ProofCode EAInterpretation FullNATInterpretation
  HSetSemantics CertifiedForwardTranslation CertifiedProofSearch.
From Pi1Reification Require Cuts Enumeration.
From Pi1Stages Require Search.
From CutTransfer Require Transfer.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition margin (two : bool) (n : nat) := if two then 0 else n.

Definition forward_test two index source n out :=
  match Enumeration.decode index with
  | Some phi =>
      implb (pi1_pred_sentenceb phi && check_code_for TEA (Cuts.on_cut two phi) source)
        (check_code_for TH (full_nat_translation (margin two n) phi) out)
  | None => true
  end.

Definition total two := forall (index source : N), exists (n : nat) (out : N),
  forward_test two index source n out = true.

Theorem forward_exact two : total two <->
  forall phi, pi1_pred_sentenceb phi = true -> Provable TEA (Cuts.on_cut two phi) ->
    exists n, Provable TH (full_nat_translation (margin two n) phi).
Proof.
  split.
  - intros all phi accepted d.
    destruct (@code_checker_complete TEA _ d) as [source ok].
    destruct (all (Enumeration.code phi) source) as (n & out & pass).
    unfold forward_test in pass. rewrite Enumeration.decode_own, accepted, ok in pass.
    exists n. exact (@code_checker_sound TH _ out pass).
  - intros build index source. unfold forward_test.
    destruct (Enumeration.decode index) as [phi|]; [|now exists 0, N0].
    destruct (pi1_pred_sentenceb phi && check_code_for TEA (Cuts.on_cut two phi) source)
      eqn:ok; [|now exists 0, N0].
    apply andb_true_iff in ok as [accepted checked].
    destruct (build phi accepted (@code_checker_sound TEA _ source checked)) as [n d].
    destruct (@code_checker_complete TH _ d) as [out pass]. now exists n, out.
Qed.

Theorem classical_total (classic : h_classical) two : total two.
Proof.
  apply forward_exact. destruct two; intros phi accepted d.
  - exists 0. exact (ea_h_double_superexp_conservation classic phi accepted d).
  - exact (ea_h_superexp_conservation classic phi accepted d).
Qed.

Definition compile two (all : total two) phi (valid : pi1_pred_sentenceb phi = true)
    (source : Provable TEA (Cuts.on_cut two phi)) :
    {n : nat & Transfer.family (full_nat_translation (margin two n) phi)}.
Proof.
  pose (target := fun n => full_nat_translation (margin two n) phi).
  pose (available := proj1 (forward_exact two) all phi valid source).
  pose (found := @certified_proof_search TH target available).
  exists (checked_margin found).
  exact (@Transfer.from_certificate _ _ (certificate_ok (family_checked found))).
Defined.

Definition reverse_test index n word out :=
  match Enumeration.decode index with
  | Some phi =>
      implb (pi1_pred_sentenceb phi && Search.accepts (full_nat_translation n phi) word)
        (check_code_for TEA (ea_superexp_translation phi) out)
  | None => true
  end.

Theorem reverse_exact :
  (forall (index : N) (n word : nat), exists out, reverse_test index n word out = true) <->
  forall phi, pi1_pred_sentenceb phi = true -> forall m b,
    Transfer.closed_at (Transfer.classifier phi m b) -> Provable TEA (ea_superexp_translation phi).
Proof.
  rewrite <- Search.reverse_inclusion. split.
  - intros all phi valid m word checked.
    destruct (all (Enumeration.code phi) m word) as [out pass].
    unfold reverse_test in pass. rewrite Enumeration.decode_own, valid, checked in pass.
    now exists out.
  - intros recover index n word. unfold reverse_test.
    destruct (Enumeration.decode index) as [phi|]; [|now exists N0].
    destruct (pi1_pred_sentenceb phi && Search.accepts (full_nat_translation n phi) word)
      eqn:ok; [|now exists N0].
    apply andb_true_iff in ok as [accepted checked]. exact (recover phi accepted n word checked).
Qed.

Print Assumptions forward_exact.
Print Assumptions classical_total.
Print Assumptions compile.
Print Assumptions reverse_exact.
