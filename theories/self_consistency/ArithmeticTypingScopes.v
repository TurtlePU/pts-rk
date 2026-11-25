(** Original context, subject and type scopes of auxiliary typing. All
    model capacities are derived from the two explicit source-envelope bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticCallBounds
  ArithmeticTreeDeductions ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier
  ArithmeticNormalCallBounds ArithmeticNormalLookupCarrier ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingContext
  ArithmeticTypingNormalCarrier ArithmeticTypingNormality ArithmeticAuxiliaryScope ArithmeticWellFormedScope.
Module ArithmeticTypingScopes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticScopeCarrier.ArithmeticScopeCarrier
  ArithmeticNormalCallBounds.ArithmeticNormalCallBounds ArithmeticNormalLookupCarrier.ArithmeticNormalLookupCarrier
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.
Definition source_bound G V B W (HC:derives G (Le (scope_limit (Add V B)) W)) : derives G (Le V W).
Proof. eapply transitive;[apply extend_right|eapply carrier_bound;exact HC]. Defined.
Definition declaration_capacity G V B W (HC:derives G (Le (scope_limit (Add V B)) W)) : derives G (Le (scope_limit V) W).
Proof. eapply head_bound;[exact HC|apply extend_right|apply extend_right]. Defined.
Definition context_head G V B W T n D (HC:derives G (Le (scope_limit (Add V B)) W))
  (HF:derives G (fact T (Succ V) Wf [n;D])) : derives G (Le (invoke Context [n;D]) W).
Proof.
  eapply transitive with (t:=query Wf [n;D]).
  - apply pair_monotone;[apply (numeral_order 3 8);lia|apply reflexive].
  - eapply transitive;[apply reflects;eapply and_left;exact HF|eapply source_bound;exact HC].
Defined.
Definition subject_head G V B W T n D t A (HC:derives G (Le (scope_limit (Add V B)) W))
  (HF:derives G (fact T (Succ V) Typing [n;D;t;A])) : derives G (Le (invoke Scope [n;t]) W).
Proof.
  eapply head_bound;[exact HC| |];eapply transitive;
    [apply reflects;exact (field_bound G T (Succ V) (slot Typing) [n;D;t;A] 0 HF)|apply extend_right|
      apply reflects;exact (field_bound G T (Succ V) (slot Typing) [n;D;t;A] 2 HF)|apply extend_right].
Defined.
Definition typing_scopes G V B W Z R S T U n D t A
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HF:derives G (fact T (Succ V) Typing [n;D;t;A])) :
  derives G (And (ArithmeticCheckerFacts.fact S (Succ W) Context [n;D])
    (And (ArithmeticCheckerFacts.fact S (Succ W) Scope [n;t]) (ArithmeticCheckerFacts.fact S (Succ W) Scope [n;A]))).
Proof.
  pose proof (ArithmeticTypingContext.typing_context G V R (Succ B) T n D t A HT HF) as HW.
  apply and_intro.
  - eapply ArithmeticWellFormedScope.context_scope;
      [eapply original_bound;exact HC|eapply declaration_capacity;exact HC|exact HR|exact HS|exact HT|exact HW|
        exact (context_head G V B W T n D HC HW)].
  - apply and_intro.
    + eapply ArithmeticAuxiliaryScope.typing_scope;[eapply original_bound;exact HC|exact HR|exact HS|exact HT|exact HF|
        exact (subject_head G V B W T n D t A HC HF)].
    + eapply (ArithmeticAuxiliaryScope.normal_scope _ true);[apply reflexive|exact HS|exact HS|exact HU| |
        exact (ArithmeticTypingNormalCarrier.scope_head G V B W T n D t A HC HF)].
      exact (ArithmeticTypingNormality.type_normal G V B W Z R S T U n D t A HC HZ HR HS HT HU HF).
Defined.
End ArithmeticTypingScopes.
Print Assumptions ArithmeticTypingScopes.typing_scopes.
