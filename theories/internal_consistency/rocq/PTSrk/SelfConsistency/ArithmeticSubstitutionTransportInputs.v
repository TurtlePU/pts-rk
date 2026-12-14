(** Input transport and final head bounds depend only on the original
    guarded facts and the three explicit fixed capacities. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticModelCarrier ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSubstitutionTransportCarrier.
Module ArithmeticSubstitutionTransportInputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSubstitutionTransportCarrier.ArithmeticSubstitutionTransportCarrier.
Definition lift_fact G B R V Z W T op xs (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (CV:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V)) (CZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
  (CW:derives G (Le (limit Z) W)) (HF:derives G (fact R (Succ B) op xs)) : derives G (fact T (Succ W) op xs).
Proof.
  eapply ArithmeticModelCarrier.original_fact;[|exact MR|exact MT|exact HF].
  eapply transitive;[exact (source_capacity G B V Z CV CZ)|exact (target_capacity G Z W CW)].
Defined.
Definition head_bound G B R Z S W j k u v t s x h (CB:derives G (Le B Z)) (CW:derives G (Le (limit Z) W))
  (HO:derives G (fact R (Succ B) Substitute [j;u;t;s])) (HV:derives G (fact S (Succ Z) Shift [k;u;v]))
  (HX:derives G (fact S (Succ Z) Shift [k;s;x])) (HH:derives G (fact S (Succ Z) Shift [Succ k;t;h])) :
  derives G (Le (invoke Substitute [j;v;h;x]) W).
Proof.
  eapply target_head;[exact CW| | | |].
  - eapply transitive;[apply reflects;exact (field_bound G R (Succ B) Substitute [j;u;t;s] 0 HO)|exact CB].
  - apply reflects;exact (field_bound G S (Succ Z) Shift [k;u;v] 2 HV).
  - apply reflects;exact (field_bound G S (Succ Z) Shift [Succ k;t;h] 2 HH).
  - apply reflects;exact (field_bound G S (Succ Z) Shift [k;s;x] 2 HX).
Defined.
End ArithmeticSubstitutionTransportInputs.
Print Assumptions ArithmeticSubstitutionTransportInputs.lift_fact.
Print Assumptions ArithmeticSubstitutionTransportInputs.head_bound.
