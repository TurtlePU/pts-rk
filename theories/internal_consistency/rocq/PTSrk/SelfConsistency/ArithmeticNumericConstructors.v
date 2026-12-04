(** Construct ORIGINAL Positive/Natural facts inside EA from their actual
    finite-model closure. The new head's carrier bound is explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerRules
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax
  ArithmeticCheckerFacts ArithmeticPositiveCases ArithmeticLocalAssignments ArithmeticGroundClauseConstruction.
Module ArithmeticNumericConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPositiveCases.ArithmeticPositiveCases
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundClauseConstruction.ArithmeticGroundClauseConstruction.
Definition one G W T (HL:derives G (model W T (Succ W)))
  (HB:derives G (Le (invoke Positive [Succ Zero;Succ Zero]) W)) :
  derives G (fact T (Succ W) Positive [Succ Zero;Succ Zero]).
Proof.
  eapply (original_instance G positive_one 36 W T (fun _=>Zero));
    [reflexivity|exact HL| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact HB].
  intros i Hi;cbn in Hi;exfalso;lia.
Defined.
Definition digit G odd W T a x (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Positive [a;x]))
  (HB:derives G (Le (invoke Positive [constructor odd a;value odd x]) W)) :
  derives G (fact T (Succ W) Positive [constructor odd a;value odd x]).
Proof.
  eapply (original_instance G (digit_clause odd) (if odd then 38 else 37) W T (fun i=>match i with 0=>a|_=>x end));
    [destruct odd;reflexivity|exact HL| |destruct odd;apply eq_reflexivity|destruct odd;apply eq_reflexivity| |exact HB].
  - intros i Hi;rewrite locals in Hi;destruct i as [|[|i]];try (exfalso;lia).
    + apply reflects;exact (field_bound G T (Succ W) Positive [a;x] 0 HF).
    + apply reflects;exact (field_bound G T (Succ W) Positive [a;x] 1 HF).
  - destruct odd;change (derives G (And (inst (invoke Positive [a;x]) (predicate T (Succ W))) (Eq Zero Zero)));
      rewrite predicate_inst;apply and_intro;first [exact HF|apply eq_reflexivity].
Defined.
Definition zero G W T (HL:derives G (model W T (Succ W)))
  (HB:derives G (Le (invoke Natural [Zero;Zero]) W)) : derives G (fact T (Succ W) Natural [Zero;Zero]).
Proof.
  eapply (original_instance G natural_zero 39 W T (fun _=>Zero));
    [reflexivity|exact HL| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact HB].
  intros i Hi;cbn in Hi;exfalso;lia.
Defined.
Definition from_positive G W T a x (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Positive [a;x]))
  (HB:derives G (Le (invoke Natural [a;x]) W)) : derives G (fact T (Succ W) Natural [a;x]).
Proof.
  eapply (original_instance G natural_positive 40 W T (fun i=>match i with 0=>a|_=>x end));
    [reflexivity|exact HL| |apply eq_reflexivity|apply eq_reflexivity| |exact HB].
  - intros [|[|i]] Hi;try (cbn in Hi;exfalso;lia).
    + apply reflects;exact (field_bound G T (Succ W) Positive [a;x] 0 HF).
    + apply reflects;exact (field_bound G T (Succ W) Positive [a;x] 1 HF).
  - change (derives G (And (inst (invoke Positive [a;x]) (predicate T (Succ W))) (Eq Zero Zero))).
    rewrite predicate_inst;apply and_intro;[exact HF|apply eq_reflexivity].
Defined.
End ArithmeticNumericConstructors.
Print Assumptions ArithmeticNumericConstructors.one.
Print Assumptions ArithmeticNumericConstructors.digit.
Print Assumptions ArithmeticNumericConstructors.zero.
Print Assumptions ArithmeticNumericConstructors.from_positive.
