(** Literal Lookup constructors retain the original Code guard and every
    enclosing Shift, with explicit bounds on each new lookup query. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerFacts
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticGroundClauseConstruction.
Module ArithmeticLookupConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundClauseConstruction.ArithmeticGroundClauseConstruction.
Definition zero G W T D A u (HM:derives G (model W T (Succ W)))
  (HD:derives G (fact T (Succ W) Code [D])) (HS:derives G (fact T (Succ W) Shift [Zero;A;u]))
  (HB:derives G (Le (invoke Lookup [binary GExtend D A;Zero;u]) W)) :
  derives G (fact T (Succ W) Lookup [binary GExtend D A;Zero;u]).
Proof.
  eapply (original_instance G lookup_zero 61 W T (fun j=>match j with 0=>D|1=>A|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |exact HB].
  - intros [|[|[|j]]] Hj;try (cbn in Hj;exfalso;lia);apply reflects;
      first [exact (field_bound G T (Succ W) Code [D] 0 HD)|
        exact (field_bound G T (Succ W) Shift [Zero;A;u] 1 HS)|
        exact (field_bound G T (Succ W) Shift [Zero;A;u] 2 HS)].
  - change (derives G (And (inst (invoke Code [D]) (predicate T (Succ W)))
      (And (inst (invoke Shift [Zero;A;u]) (predicate T (Succ W))) (Eq Zero Zero)))).
    rewrite !predicate_inst;apply and_intro;[exact HD|apply and_intro;[exact HS|apply eq_reflexivity]].
Defined.
Definition successor G W T D A i t u (HM:derives G (model W T (Succ W)))
  (HA:derives G (fact T (Succ W) Code [A])) (HL:derives G (fact T (Succ W) Lookup [D;i;t]))
  (HS:derives G (fact T (Succ W) Shift [Zero;t;u]))
  (HB:derives G (Le (invoke Lookup [binary GExtend D A;Succ i;u]) W)) :
  derives G (fact T (Succ W) Lookup [binary GExtend D A;Succ i;u]).
Proof.
  eapply (original_instance G lookup_successor 62 W T (fun j=>match j with 0=>D|1=>A|2=>i|3=>t|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |exact HB].
  - intros [|[|[|[|[|j]]]]] Hj;try (cbn in Hj;exfalso;lia);apply reflects;
      first [exact (field_bound G T (Succ W) Lookup [D;i;t] 0 HL)|
        exact (field_bound G T (Succ W) Code [A] 0 HA)|
        exact (field_bound G T (Succ W) Lookup [D;i;t] 1 HL)|
        exact (field_bound G T (Succ W) Lookup [D;i;t] 2 HL)|
        exact (field_bound G T (Succ W) Shift [Zero;t;u] 2 HS)].
  - change (derives G (And (inst (invoke Code [A]) (predicate T (Succ W)))
      (And (inst (invoke Lookup [D;i;t]) (predicate T (Succ W)))
        (And (inst (invoke Shift [Zero;t;u]) (predicate T (Succ W))) (Eq Zero Zero))))).
    rewrite !predicate_inst;apply and_intro;[exact HA|apply and_intro;[exact HL|apply and_intro;[exact HS|apply eq_reflexivity]]].
Defined.
End ArithmeticLookupConstructors.
Print Assumptions ArithmeticLookupConstructors.zero.
Print Assumptions ArithmeticLookupConstructors.successor.
