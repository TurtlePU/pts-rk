(** Compare the nineteen generic law types with the specialized original
    observation telescope, in its physical order. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRFiniteTables DirectRBinaryTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFiniteData DirectRFiniteDomainPrefix DirectRFiniteExpressions.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeSplit GroundDegreeHorn.
Import ListNotations Codes Structural FiniteTables BinaryTables FiniteDomainPrefix.
Unset Implicit Arguments.
Definition original q := [reflexivity_application_type q Nat.eqb;symmetry_application_type q Nat.eqb;
 transitivity_application_type q Nat.eqb;unary_congruence_application_type q (capped_successor q);
 binary_congruence_application_type q(capped_addition q);binary_congruence_application_type q(capped_multiplication q);
 order_congruence_application_type q;reflexivity_application_type q Nat.leb;transitivity_application_type q Nat.leb;
 addition_zero_application_type q;addition_successor_application_type q;multiplication_zero_left_application_type q;
 multiplication_successor_application_type q;multiplication_zero_right_application_type q;
 successor_order_application_type q;addition_order_left_application_type q;addition_order_right_application_type q;
 multiplication_order_left_application_type q;multiplication_order_right_application_type q].
Ltac expose :=
 cbv beta iota zeta delta [statement GroundDegreeHorn.telescope predicate_at pair_env under
   body arity conclusion hypotheses args indices List.app seq nth map interpret formula arrows ends
   data FiniteData.data_arguments scoped spine negate bottom fold_left fold_right Nat.eqb Nat.add
   reflexivity_application_type symmetry_application_type transitivity_application_type unary_congruence_application_type
   binary_congruence_application_type order_congruence_application_type addition_zero_application_type
   addition_successor_application_type multiplication_zero_left_application_type multiplication_successor_application_type
   multiplication_zero_right_application_type successor_order_application_type addition_order_left_application_type
   addition_order_right_application_type multiplication_order_left_application_type multiplication_order_right_application_type
   expression_application_atom FiniteExpressions.denote].
Lemma layout c:map(statement c)laws=original(S c).
Proof.
 cbv beta iota zeta delta [laws original map];repeat f_equal;expose.
 all: unfold Neg,Arrow,shift;repeat first [rewrite rename_product|rewrite rename_application|rewrite rename_lift_closed|rewrite rename_selector_type].
 all:reflexivity.
Qed.
Theorem rows c : Forall2 (Core.Typed ε) (map(fun H=>finish(horn_term(S c)H))laws)(original(S c)).
Proof. rewrite <-layout;apply map_pairs;intros;now apply typed. Qed.
Print Assumptions rows.
