(** Specialization at the actual checker matrix. The native 2S source guard
    consumes a predicate sentence, before expansion into functional EA. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticSemantics EAInterpretation
  BinaryCodec SyntaxCodec.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticCheckerArithmetization
  ExplicitBinaryProofs.
From PTSHw Require HWFormulaCodec.

Module CheckArith := ArithmeticCheckerArithmetization.ArithmeticCheckerArithmetization.
Local Abbreviation source := HWFormulaCodec.EA.formula.

(** The innermost free slot of A holds w and the next holds p. Use w
    for the reflexive equality in the encoding of false. *)
Definition encoded_A := HWFormulaCodec.matrix CheckArith.A (fun i => i) 0.
Definition encoded_C := All (All (Not encoded_A)).
Definition source_2S := ea_double_superexp_translation encoded_C.

Theorem encoded_A_delta0 : delta0b TPred encoded_A = true.
Proof.
  apply delta0b_correct. split; [apply HWFormulaCodec.matrix_language |
    apply HWFormulaCodec.matrix_bounded].
Qed.

Theorem encoded_A_scoped : scoped 2 encoded_A = true.
Proof. eapply HWFormulaCodec.matrix_scoped; [apply CheckArith.A_scope | auto | lia]. Qed.

Lemma guard_two_variables p : delta0b TPred p = true -> scoped 2 p = true ->
  pi1_pred_sentenceb (All (All (Not p))) = true.
Proof.
  unfold delta0b; rewrite andb_true_iff. intros [HL HB] HS.
  unfold pi1_pred_sentenceb, closed; cbn [formula_wf scoped pi1_matrixb boundedb].
  now rewrite HL, HB, HS.
Qed.

Theorem encoded_C_guard : pi1_pred_sentenceb encoded_C = true.
Proof. apply guard_two_variables; [apply encoded_A_delta0 | apply encoded_A_scoped]. Qed.

Theorem source_2S_checked : ea_double_superexp_source_checked encoded_C = Some source_2S.
Proof. unfold ea_double_superexp_source_checked; now rewrite encoded_C_guard. Qed.

Lemma formed_2S p : pi1_pred_sentenceb p = true ->
  formula_wf TEA (ea_double_superexp_translation p) = true /\
  closed (ea_double_superexp_translation p) = true.
Proof.
  unfold pi1_pred_sentenceb; repeat rewrite andb_true_iff. intros [[HL HS] _].
  split; [apply ea_double_superexp_translation_language |
    apply ea_double_superexp_translation_scoped]; assumption.
Qed.

Theorem source_2S_formed : formula_wf TEA source_2S = true /\ closed source_2S = true.
Proof. exact (formed_2S encoded_C encoded_C_guard). Qed.

Definition formula_code (p : formula) := tree_code (enc_formula p).
Definition read_formula (c : positive) :=
  match decode_code c with Some t => dec_formula t | None => None end.

Theorem formula_roundtrip p : read_formula (formula_code p) = Some p.
Proof. unfold read_formula, formula_code; rewrite tree_code_roundtrip; apply formula_decode_encode. Qed.

Theorem encoded_C_roundtrip : read_formula (formula_code encoded_C) = Some encoded_C.
Proof. apply formula_roundtrip. Qed.

Local Abbreviation EA_holds := HWFormulaCodec.EA.holds.
Local Abbreviation EA_extend := HWFormulaCodec.EA.extend.
Local Abbreviation agrees rho v := (HWFormulaCodec.valuation_agrees rho (fun i => i) v).

Lemma all_standard h (p : source) :
  (forall rho v, agrees rho v -> (predicate_arithmetic_denote rho h <-> EA_holds v p)) ->
  forall rho v, agrees rho v ->
  (predicate_arithmetic_denote rho (All h) <-> EA_holds v (HWFormulaCodec.EA.All p)).
Proof.
  intros IH rho v Hv.
  assert (under : forall n, agrees (extend_valuation (N.of_nat n) rho) (EA_extend n v)).
  { intros n [|i]; [reflexivity | apply Hv]. }
  split.
  - intros H n. apply (proj1 (IH _ _ (under n))), H.
  - intros H x. rewrite <- (N2Nat.id x).
    apply (proj2 (IH _ _ (under (N.to_nat x)))), H.
Qed.

Lemma sentence_standard p : forall rho v, agrees rho v ->
  (predicate_arithmetic_denote rho (All (All (Not (HWFormulaCodec.matrix p (fun i => i) 0)))) <->
   EA_holds v (HWFormulaCodec.EA.All (HWFormulaCodec.EA.All
     (HWFormulaCodec.EA.Not (HWFormulaCodec.EA.embed p))))).
Proof.
  apply all_standard, all_standard. intros rho v Hv.
  change ((~ predicate_arithmetic_denote rho (HWFormulaCodec.matrix p (fun i => i) 0)) <->
    (~ EA_holds v (HWFormulaCodec.EA.embed p))).
  now rewrite (HWFormulaCodec.matrix_standard p _ 0 rho v Hv).
Qed.

Theorem encoded_C_standard rho v : agrees rho v ->
  (predicate_arithmetic_denote rho encoded_C <-> EA_holds v CheckArith.C).
Proof. exact (sentence_standard CheckArith.A rho v). Qed.

Theorem source_2S_standard_exact rho :
  formula_denote rho source_2S <-> forall p, ExplicitBinaryProofs.proof_of_bottom p = false.
Proof.
  set (v := fun i => N.to_nat (rho i)).
  assert (Hv : agrees rho v) by (intro i; symmetry; apply N2Nat.id).
  exact (iff_trans (@ea_double_superexp_translation_standard encoded_C rho)
    (iff_trans (encoded_C_standard rho v Hv) (CheckArith.C_standard_exact v))).
Qed.

Print Assumptions encoded_A_delta0.
Print Assumptions encoded_A_scoped.
Print Assumptions encoded_C_guard.
Print Assumptions source_2S_checked.
Print Assumptions source_2S_formed.
Print Assumptions encoded_C_roundtrip.
Print Assumptions encoded_C_standard.
Print Assumptions source_2S_standard_exact.
