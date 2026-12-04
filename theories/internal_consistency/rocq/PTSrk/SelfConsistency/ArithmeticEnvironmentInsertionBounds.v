(** Lookup transport needs only a cubic tuple bound. The strict field
    bound supplies room for the shifted variable index in the same source cap. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticPairDeductions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPositiveMonotonicity ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticHereditaryCarrier ArithmeticEnvironmentLookupShiftConstruction.
Module ArithmeticEnvironmentInsertionBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentLookupShiftConstruction.ArithmeticEnvironmentLookupShiftConstruction.
Definition strict_field G op xs j : derives G (Le (Succ (nth j xs Zero)) (invoke op xs)).
Proof. eapply transitive;[apply successor_monotone,ArithmeticCallBounds.field|apply ArithmeticPairDeductions.right_bound]. Defined.
Definition lookup_successor_bound G W T E i u (HF:derives G (fact T (Succ W) EnvGet [E;i;u])) :
  derives G (Le (Succ i) W).
Proof. eapply transitive;[exact (strict_field G (slot EnvGet) [E;i;u] 1)|apply reflects;eapply and_left;exact HF]. Defined.
Definition carrier G W Y (HC:derives G (Le (limit W) Y)) : derives G (Le W Y).
Proof. eapply transitive;[exact (call_field G (slot EnvGet) [W;W;W] 0)|exact HC]. Defined.
Definition same_external G R d : derives G (included R R d).
Proof. unfold included,before,BAll;apply all_intro,imp_intro,imp_intro,imp_intro,here. Defined.
Definition export G W Y R d T U op xs
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (HF:derives G (fact T (Succ W) op xs)) : derives G (fact U (Succ Y) op xs).
Proof. eapply ArithmeticHereditaryCarrier.fact_inclusion;
  [exact (carrier G W Y HC)|apply reflexive|apply same_external|exact MT|exact MU|exact HF]. Defined.
End ArithmeticEnvironmentInsertionBounds.
Print Assumptions ArithmeticEnvironmentInsertionBounds.export.
Print Assumptions ArithmeticEnvironmentInsertionBounds.lookup_successor_bound.
