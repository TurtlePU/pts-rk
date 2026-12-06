(** The numerical forward question can also use only original PTS packets
    on output. Each successful packet contains its actual stage. *)
From Stdlib Require Import Arith.PeanoNat Arith.Cantor Bool.Bool NArith.NArith Logic.ConstructiveEpsilon.
From Hw Require Import Theories Hilbert EAInterpretation FullNATInterpretation ProofCode HSetSemantics.
From Pi1Reification Require Cuts Enumeration.
From Pi1Stages Require Search.
From CutTransfer Require Transfer.
From Pi1Limits Require NumericTransfer.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition test two index source n out :=
  match Enumeration.decode index with
  | Some phi =>
      implb (pi1_pred_sentenceb phi && check_code_for TEA (Cuts.on_cut two phi) source)
        (Search.accepts (full_nat_translation (NumericTransfer.margin two n) phi) out)
  | None => true
  end.
Definition total two := forall (index source : N), exists n out, test two index source n out = true.

Definition produces two := forall phi, pi1_pred_sentenceb phi = true ->
  Provable TEA (Cuts.on_cut two phi) ->
  {n : nat & Transfer.family (full_nat_translation (NumericTransfer.margin two n) phi)}.

Lemma from_compiler two (build : produces two) : total two.
Proof.
  intros index source. unfold test.
  destruct (Enumeration.decode index) as [phi|]; [|now exists 0, 0].
  destruct (pi1_pred_sentenceb phi && check_code_for TEA (Cuts.on_cut two phi) source)
    eqn:ok; [|now exists 0, 0].
  apply andb_true_iff in ok as [shape paid].
  destruct (build phi shape (@code_checker_sound TEA _ source paid)) as [n [b eventual]].
  destruct (Search.complete _ b (eventual b (Nat.le_refl b))) as [out checked].
  now exists n, out.
Qed.

Definition trial two phi i :=
  let '(n,w) := Cantor.of_nat i in
  Search.accepts (full_nat_translation (NumericTransfer.margin two n) phi) w.

Definition compile two (all : total two) : produces two.
Proof.
  intros phi shape typed.
  assert (hit : exists i, trial two phi i=true).
  { destruct (@code_checker_complete TEA _ typed) as [c ok].
    destruct (all (Enumeration.code phi) c) as (n & w & pass).
    unfold test in pass. rewrite Enumeration.decode_own, shape, ok in pass.
    exists (Cantor.to_nat (n,w)). unfold trial. now rewrite Cantor.cancel_of_to. }
  destruct (constructive_indefinite_ground_description_nat
    (fun i => trial two phi i=true) (fun _ => Bool.bool_dec _ _) hit) as [i ok].
  unfold trial in ok. destruct (Cantor.of_nat i) as [n w].
  exists n. exact (Search.read _ w ok).
Defined.
Theorem exact two : total two <-> inhabited (produces two).
Proof. split; [intro h; constructor; apply compile,h|intros [f];apply from_compiler,f]. Qed.
Theorem classically (classic : h_classical) two : total two.
Proof. apply from_compiler. exact (NumericTransfer.compile two (NumericTransfer.classical_total classic two)). Qed.
Print Assumptions compile.
Print Assumptions exact.
Print Assumptions classically.
