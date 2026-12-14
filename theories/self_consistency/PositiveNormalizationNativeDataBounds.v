(** Sizes of actual ORIGINAL annotated PTS witness terms. The measure is
    Bounds.encodingSize, including lambda annotations and unary literal/index
    sizes. These are syntax bounds for the existing concrete builders, not
    execution-time, native admission or arithmetic-domain closure claims. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith NArith.Nnat PArith.Pnat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  BranchingCarrier NamedBeta PositiveNormalizationSyntaxBounds
  ResourceSourceLiftBinary ResourceSourceLiftBinaryRealization.
Import ListNotations.

Module PositiveNormalizationNativeDataBounds.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds.

Definition terms_weight {n}(ts:list(Term nat n)) :=
  fold_right(fun t z=>encodingSize t+z)0 ts.

Lemma term_in_weight n(t:Term nat n)ts : In t ts -> encodingSize t<=terms_weight ts.
Proof.
  intro H;induction ts as[|x xs IH];[contradiction|].
  destruct H as[<-|H];unfold terms_weight in *;cbn[fold_right];[lia|].
  specialize(IH H);lia.
Qed.

Theorem apply_spine_size n(f:Term nat n)args :
  encodingSize(NamedBeta.NamedBeta.apply_spine f args)=
  encodingSize f+length args+terms_weight args.
Proof.
  revert f;induction args as[|a args IH];intro f;
    cbn[NamedBeta.NamedBeta.apply_spine length terms_weight fold_right].
  - lia.
  - rewrite IH;cbn[encodingSize];unfold terms_weight;lia.
Qed.

Lemma all_tags t : In t InternalCarrier.InternalCarrier.tags.
Proof. destruct t;cbn[InternalCarrier.InternalCarrier.tags In];auto 32. Qed.

Definition quote_constant := 2+encodingSize BranchingCarrier.BranchingCarrier.pair+
  terms_weight(map BranchingCarrier.BranchingCarrier.atom InternalCarrier.InternalCarrier.tags).
Definition generation_constant := 4+quote_constant+
  encodingSize BranchingCarrier.BranchingCarrier.gen_pair+
  terms_weight(map BranchingCarrier.BranchingCarrier.gen_atom InternalCarrier.InternalCarrier.tags).

Lemma quote_atom_bound t :
  encodingSize(BranchingCarrier.BranchingCarrier.atom t)<=quote_constant.
Proof.
  pose proof(term_in_weight 0 (BranchingCarrier.BranchingCarrier.atom t)
    (map BranchingCarrier.BranchingCarrier.atom InternalCarrier.InternalCarrier.tags)
    (in_map _ _ _ (all_tags t))).
  unfold quote_constant;lia.
Qed.

Lemma generation_atom_bound t :
  encodingSize(BranchingCarrier.BranchingCarrier.gen_atom t)<=generation_constant.
Proof.
  pose proof(term_in_weight 0 (BranchingCarrier.BranchingCarrier.gen_atom t)
    (map BranchingCarrier.BranchingCarrier.gen_atom InternalCarrier.InternalCarrier.tags)
    (in_map _ _ _ (all_tags t))).
  unfold generation_constant;lia.
Qed.

Theorem quote_size c :
  encodingSize(BranchingCarrier.BranchingCarrier.quote c)<=quote_constant*code_size c.
Proof.
  induction c as[t|x IHx y IHy];cbn[BranchingCarrier.BranchingCarrier.quote code_size].
  - pose proof(quote_atom_bound t);lia.
  - unfold BranchingCarrier.BranchingCarrier.PairTerm.
    rewrite Structural.lift_closed_zero;cbn[encodingSize].
    unfold quote_constant in *;nia.
Qed.

Theorem generation_size c :
  encodingSize(BranchingCarrier.BranchingCarrier.generation4 c)<=
    generation_constant*code_size c*code_size c.
Proof.
  induction c as[t|x IHx y IHy];cbn[BranchingCarrier.BranchingCarrier.generation4 code_size].
  - pose proof(generation_atom_bound t);lia.
  - cbn[encodingSize].
    pose proof(quote_size x);pose proof(quote_size y).
    unfold generation_constant in *;nia.
Qed.

Import ResourceSourceLiftBinary.ResourceSourceLiftBinary
  ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization.

Definition binary_terms := [pos_one;pos_step true;pos_step false;
  num_zero;num_positive;succ_zero;succ_one;succ_even;succ_odd].
Definition binary_constant := 4+quote_constant+terms_weight binary_terms.
Definition binary_budget n := 8*binary_constant*(S n)^4.

Lemma binary_fixed_bound t : In t binary_terms -> encodingSize t<=binary_constant.
Proof.
  intro H;pose proof(term_in_weight 0 t binary_terms H).
  unfold binary_constant;lia.
Qed.
Lemma binary_constant_positive : 4<=binary_constant /\ quote_constant<=binary_constant.
Proof. unfold binary_constant;lia. Qed.
Lemma quoted_positive_bound p :
  encodingSize(BranchingCarrier.BranchingCarrier.quote(encode_positive p))<=
    binary_constant*(2*Pos.to_nat p+1).
Proof.
  pose proof(quote_size(encode_positive p)).
  pose proof(positive_code_value_bound p);pose proof binary_constant_positive;nia.
Qed.
Ltac binary_fixed t := pose proof(binary_fixed_bound t
  ltac:(unfold binary_terms;cbn[In];auto 12)).

Local Opaque pos_one pos_step num_zero num_positive succ_zero succ_one succ_even succ_odd.

Theorem positive_witness_size p :
  encodingSize(positive_witness p)<=binary_constant*(S(Pos.to_nat p))^3.
Proof.
  induction p;cbn[positive_witness encodingSize];
    rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO.
  - binary_fixed(pos_step false);pose proof(quoted_positive_bound p).
    pose proof(Pos2Nat.is_pos p);pose proof binary_constant_positive;cbn[Nat.pow]in *;nia.
  - binary_fixed(pos_step true);pose proof(quoted_positive_bound p).
    pose proof(Pos2Nat.is_pos p);pose proof binary_constant_positive;cbn[Nat.pow]in *;nia.
  - binary_fixed pos_one;cbn[Pos.to_nat Nat.pow];nia.
Qed.

Theorem positive_successor_witness_size p :
  encodingSize(positive_successor_witness p)<=binary_constant*(S(Pos.to_nat p))^4.
Proof.
  induction p;cbn[positive_successor_witness carry_application encodingSize];
    rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO.
  - binary_fixed succ_odd;pose proof(quoted_positive_bound p).
    pose proof(quoted_positive_bound(Pos.succ p)).
    rewrite Pos2Nat.inj_succ in H1.
    pose proof(positive_witness_size p);pose proof(Pos2Nat.is_pos p).
    pose proof binary_constant_positive;cbn[Nat.pow]in *;nia.
  - binary_fixed succ_even;pose proof(quoted_positive_bound p).
    pose proof(positive_witness_size p);pose proof(Pos2Nat.is_pos p).
    pose proof binary_constant_positive;cbn[Nat.pow]in *;nia.
  - binary_fixed succ_one;cbn[Pos.to_nat Nat.pow];nia.
Qed.

Theorem natural_witness_size n : encodingSize(natural_witness n)<=binary_budget n.
Proof.
  unfold natural_witness;pose proof(Nat2N.id n)as E.
  destruct(N.of_nat n)as[|p];cbn[N.to_nat]in E;subst n.
  - binary_fixed num_zero;unfold binary_budget;cbn[Nat.pow];nia.
  - cbn[encodingSize];binary_fixed num_positive.
    pose proof(quoted_positive_bound p);pose proof(positive_witness_size p).
    pose proof binary_constant_positive;unfold binary_budget;cbn[Nat.pow]in *;nia.
Qed.

Theorem natural_successor_witness_size n :
  encodingSize(natural_successor_witness n)<=binary_budget n.
Proof.
  unfold natural_successor_witness;pose proof(Nat2N.id n)as E.
  destruct(N.of_nat n)as[|p];cbn[N.to_nat]in E;subst n.
  - binary_fixed succ_zero;unfold binary_budget;cbn[Nat.pow];nia.
  - pose proof(positive_successor_witness_size p);unfold binary_budget;nia.
Qed.

End PositiveNormalizationNativeDataBounds.
Print Assumptions PositiveNormalizationNativeDataBounds.apply_spine_size.
Print Assumptions PositiveNormalizationNativeDataBounds.quote_size.
Print Assumptions PositiveNormalizationNativeDataBounds.generation_size.
Print Assumptions PositiveNormalizationNativeDataBounds.positive_witness_size.
Print Assumptions PositiveNormalizationNativeDataBounds.positive_successor_witness_size.
Print Assumptions PositiveNormalizationNativeDataBounds.natural_witness_size.
Print Assumptions PositiveNormalizationNativeDataBounds.natural_successor_witness_size.
