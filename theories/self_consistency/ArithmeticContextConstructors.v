(** Actual empty/extension constructors for the original Context relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerRules
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticCheckerFacts
  ArithmeticLocalAssignments ArithmeticGroundClauseConstruction ArithmeticStructuralCallBounds.
Module ArithmeticContextConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundClauseConstruction.ArithmeticGroundClauseConstruction
  ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Definition empty G W T (HL:derives G (model W T (Succ W)))
  (HB:derives G (Le (invoke Context [Zero;atom GEmpty]) W)) : derives G (fact T (Succ W) Context [Zero;atom GEmpty]).
Proof. eapply (original_instance G context_empty 46 W T (fun _=>Zero));
  [reflexivity|exact HL| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact HB].
  intros i Hi;cbn in Hi;exfalso;lia. Defined.
Definition extension G W T n D A (HL:derives G (model W T (Succ W)))
  (HD:derives G (fact T (Succ W) Context [n;D])) (HA:derives G (fact T (Succ W) Scope [n;A]))
  (HB:derives G (Le (invoke Context [Succ n;binary GExtend D A]) W)) :
  derives G (fact T (Succ W) Context [Succ n;binary GExtend D A]).
Proof.
  eapply (original_instance G context_extend 47 W T (fun i=>match i with 0=>n|1=>D|_=>A end));
    [reflexivity|exact HL| |apply eq_reflexivity|apply eq_reflexivity| |exact HB].
  - intros [|[|[|i]]] Hi;try (cbn in Hi;exfalso;lia);apply reflects;
      first [exact (field_bound G T (Succ W) Context [n;D] 0 HD)|
        exact (field_bound G T (Succ W) Context [n;D] 1 HD)|exact (field_bound G T (Succ W) Scope [n;A] 1 HA)].
  - change (derives G (And (inst (invoke Context [n;D]) (predicate T (Succ W)))
      (And (inst (invoke Scope [n;A]) (predicate T (Succ W))) (Eq Zero Zero)))).
    rewrite !predicate_inst;apply and_intro;[exact HD|apply and_intro;[exact HA|apply eq_reflexivity]].
Defined.
Definition parent_bound G n D A : derives G (Le (invoke Context [n;D]) (invoke Context [Succ n;binary GExtend D A])).
Proof.
  apply pair_monotone;[apply reflexive|apply pair_monotone;[apply successor_right,reflexive|]].
  apply pair_monotone;[apply forget_successor,forget_successor,first_double|apply reflexive].
Defined.
End ArithmeticContextConstructors.
Print Assumptions ArithmeticContextConstructors.empty.
Print Assumptions ArithmeticContextConstructors.extension.
Print Assumptions ArithmeticContextConstructors.parent_bound.
