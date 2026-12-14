(** Literal input measures for the existing six-rule source producer.
    Numerical labels in operational term fields use encodingSize; stored
    certificates use the existing finite-alphabet encoding. Conversion only
    traverses its first premise, as does the actual producer. These measures
    make no claim about arithmetic-domain admission or bit runtime. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Rank Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes StructuralCodes
  CertificateSerialization PositiveNormalizationSyntaxBounds
  PositiveNormalizationSourceCoverage.

Module PositiveNormalizationSourceInput.
Import NativeProofCodes.NativeProofCodes
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage.

Fixpoint context_weight {n} (G : Ctx nat n) : nat :=
  match G with ε => 0 | D & A => S (context_weight D + encodingSize A) end.

Fixpoint source_weight {n} (p : Certificate n) : nat :=
  S (code_size (encode_certificate p) +
    match p with
    | SortRule _ => 0
    | VariableRule _ A => encodingSize A
    | ProductRule A B _ _ p q =>
        encodingSize A + encodingSize B + source_weight p + source_weight q
    | AbstractionRule A t B _ p q =>
        encodingSize A + encodingSize t + encodingSize B + source_weight p + source_weight q
    | ApplicationRule f u A B p q =>
        encodingSize f + encodingSize u + encodingSize A + encodingSize B +
        source_weight p + source_weight q
    | ConversionRule t A B _ p _ _ =>
        encodingSize t + encodingSize A + encodingSize B + source_weight p
    end).

Fixpoint source_depth {n} (p : Certificate n) : nat :=
  match p with
  | SortRule _ | VariableRule _ _ => 1
  | ProductRule _ _ _ _ p q | AbstractionRule _ _ _ _ p q |
    ApplicationRule _ _ _ _ p q => S (Nat.max (source_depth p) (source_depth q))
  | ConversionRule _ _ _ _ p _ _ => S (source_depth p)
  end.

Definition source_input {n} (G : Ctx nat n) (p : Certificate n) :=
  1 + n + context_weight G + source_weight p.

Lemma literal_encoding n (t : Term nat n) :
  RankEstimate.maxRankLiteral t <= encodingSize t.
Proof. induction t; cbn [RankEstimate.maxRankLiteral encodingSize]; lia. Qed.

Lemma context_literal_weight n (G : Ctx nat n) :
  context_literal G <= context_weight G.
Proof.
  induction G; cbn [context_literal context_weight]; [lia|].
  pose proof (literal_encoding _ t); lia.
Qed.

Lemma formation_budget_weight n (G : Ctx nat n) (P : Term nat n) :
  formation_budget G P <= context_weight G + 2 * encodingSize P.
Proof.
  unfold formation_budget.
  pose proof (context_literal_weight _ G).
  pose proof (literal_encoding _ P).
  pose proof (nodes_encoding _ P); lia.
Qed.

Lemma source_weight_positive n (p : Certificate n) : 1 <= source_weight p.
Proof. destruct p; cbn [source_weight]; lia. Qed.

Lemma source_code_weight n (p : Certificate n) :
  code_size (encode_certificate p) <= source_weight p.
Proof. destruct p; cbn [source_weight]; lia. Qed.

Lemma source_depth_weight n (p : Certificate n) : source_depth p <= source_weight p.
Proof. induction p; cbn [source_depth source_weight]; lia. Qed.

Lemma source_input_positive n (G : Ctx nat n) (p : Certificate n) :
  1 <= source_input G p.
Proof. unfold source_input; lia. Qed.

End PositiveNormalizationSourceInput.
Print Assumptions PositiveNormalizationSourceInput.formation_budget_weight.
Print Assumptions PositiveNormalizationSourceInput.source_depth_weight.
