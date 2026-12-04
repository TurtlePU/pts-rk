(** Explicit capacities for type-normality construction, all obtained from
    the guarded source typing fact and polynomial source-carrier bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
  ArithmeticCallBounds ArithmeticTreeDeductions ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticScopeCarrier ArithmeticNormalCarrier ArithmeticNormalCallBounds ArithmeticNormalLookupCarrier ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
Module ArithmeticTypingNormalCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticScopeCarrier.ArithmeticScopeCarrier ArithmeticNormalCarrier.ArithmeticNormalCarrier
  ArithmeticNormalCallBounds.ArithmeticNormalCallBounds ArithmeticNormalLookupCarrier.ArithmeticNormalLookupCarrier
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.
Definition readback_capacity G V B Z (HC:derives G (Le (both_head (Add V B) (Add V B)) Z)) :
  derives G (Le (limit V) Z).
Proof. exact (both_fields G (Add V B) Z V V HC (extend_right G V B) (extend_right G V B)). Defined.
Definition scope_head G V B W T n D t A (HC:derives G (Le (scope_limit (Add V B)) W))
  (HF:derives G (fact T (Succ V) Typing [n;D;t;A])) : derives G (Le (invoke Scope [n;A]) W).
Proof.
  eapply head_bound;[exact HC| |];eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (slot Typing) [n;D;t;A] 0 HF)|apply extend_right|
    apply reflects;exact (field_bound G T (Succ V) (slot Typing) [n;D;t;A] 3 HF)|apply extend_right].
Defined.
Definition normal_head G V B Z T n D t A (HC:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HF:derives G (fact T (Succ V) Typing [n;D;t;A])) : derives G (Le (both_head n A) Z).
Proof.
  eapply both_fields;[exact HC| |];eapply transitive;[apply reflects;exact (field_bound G T (Succ V) (slot Typing) [n;D;t;A] 0 HF)|apply extend_right|
    apply reflects;exact (field_bound G T (Succ V) (slot Typing) [n;D;t;A] 3 HF)|apply extend_right].
Defined.
Definition natural_zero_bound G E W (HC:derives G (Le (scope_limit E) W)) :
  derives G (Le (invoke Natural [Zero;Zero]) W).
Proof.
  eapply transitive;[|exact HC].
  apply pair_monotone;[apply (numeral_order 1 2);lia|].
  apply pair_monotone;[apply zero|apply pair_monotone;[apply zero|apply reflexive]].
Defined.
End ArithmeticTypingNormalCarrier.
Print Assumptions ArithmeticTypingNormalCarrier.readback_capacity.
Print Assumptions ArithmeticTypingNormalCarrier.scope_head.
Print Assumptions ArithmeticTypingNormalCarrier.normal_head.
Print Assumptions ArithmeticTypingNormalCarrier.natural_zero_bound.
