(** Fixed capacities for actual lookup insertion. Raw Context supplies Code
    independently of target typing, and ordered Shift completion constructs the
    new enclosing shift rather than assuming a commuting edge. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSerializationBounds ArithmeticContextInsertionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
  ArithmeticDigitBounds ArithmeticPairDeductions ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticModelCarrier ArithmeticSerializationCarrier
  ArithmeticLookupScope ArithmeticScopeSerialization ArithmeticContextSerialization ArithmeticShiftOutputSyntax ArithmeticShiftTotality
  ArithmeticShiftReverseCompletion ArithmeticIndexBump ArithmeticIndexBumpTotality ArithmeticLookupShiftSetup.
Module ArithmeticLookupShiftCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticIndexBump.ArithmeticIndexBump ArithmeticLookupShiftSetup.ArithmeticLookupShiftSetup.
Definition source_scope_bound G P (H:derives G (conditions P)) : derives G (Le (src_bound P) (scope_bound P)).
Proof. exact (ArithmeticScopeCarrier.carrier_bound G _ _ (scope_capacity G P H)). Defined.
Definition source_successor_scope G P (H:derives G (conditions P)) : derives G (Le (Succ (src_bound P)) (scope_bound P)).
Proof.
  eapply transitive;[|exact (scope_capacity G P H)].
  unfold ArithmeticScopeCarrier.scope_limit.
  eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition scope_shift_bound G P (H:derives G (conditions P)) : derives G (Le (scope_bound P) (shift_bound P)).
Proof. eapply transitive;[apply ArithmeticShiftEnvelopes.carrier_bound|exact (shift_capacity G P H)]. Defined.
Definition source_shift_bound G P (H:derives G (conditions P)) : derives G (Le (src_bound P) (shift_bound P)).
Proof. eapply transitive;[exact (source_scope_bound G P H)|exact (scope_shift_bound G P H)]. Defined.
Definition source_context_bound G P (H:derives G (conditions P)) : derives G (Le (src_bound P) (context_bound P)).
Proof. eapply transitive;[exact (source_shift_bound G P H)|exact (context_capacity G P H)]. Defined.
Definition source_successor_context G P (H:derives G (conditions P)) : derives G (Le (Succ (src_bound P)) (context_bound P)).
Proof. eapply transitive;[exact (source_successor_scope G P H)|eapply transitive;[exact (scope_shift_bound G P H)|exact (context_capacity G P H)]]. Defined.
Definition serialization_capacity G P (H:derives G (conditions P)) :
  derives G (Le (ArithmeticSerializationBounds.limit (context_bound P)) (target_bound P)).
Proof. eapply transitive;[apply extend_right|exact (target_capacity G P H)]. Defined.
Definition context_target_bound G P (H:derives G (conditions P)) : derives G (Le (context_bound P) (target_bound P)).
Proof. eapply transitive;[apply ArithmeticSerializationCarrier.carrier_bound|exact (serialization_capacity G P H)]. Defined.
Definition shift_target_bound G P (H:derives G (conditions P)) : derives G (Le (shift_bound P) (target_bound P)).
Proof. eapply transitive;[exact (context_capacity G P H)|exact (context_target_bound G P H)]. Defined.
Definition source_target_bound G P (H:derives G (conditions P)) : derives G (Le (src_bound P) (target_bound P)).
Proof. eapply transitive;[exact (source_shift_bound G P H)|exact (shift_target_bound G P H)]. Defined.
Definition old_fact G P op xs (H:derives G (conditions P))
  (HF:derives G (fact (src_table P) (Succ (src_bound P)) op xs)) :
  derives G (fact (target_table P) (Succ (target_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_target_bound G P H) (source_original G P H) (target_original G P H) HF). Defined.
Definition shifted_fact G P op xs (H:derives G (conditions P))
  (HF:derives G (fact (shift_table P) (Succ (shift_bound P)) op xs)) :
  derives G (fact (target_table P) (Succ (target_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (shift_target_bound G P H) (shift_original G P H) (target_original G P H) HF). Defined.
Definition context_code G P n D (H:derives G (conditions P))
  (HF:derives G (fact (context_table P) (Succ (context_bound P)) Context [n;D])) :
  derives G (fact (target_table P) (Succ (target_bound P)) Code [D]).
Proof. exact (ArithmeticContextSerialization.context_code G _ _ _ _ n D (context_original G P H) (target_original G P H) (serialization_capacity G P H) HF). Defined.
Definition scope_code G P n t (H:derives G (conditions P))
  (HF:derives G (fact (context_table P) (Succ (context_bound P)) Scope [n;t])) :
  derives G (fact (target_table P) (Succ (target_bound P)) Code [t]).
Proof. exact (ArithmeticScopeSerialization.scope_code G _ _ _ _ n t (context_original G P H) (target_original G P H) (serialization_capacity G P H) HF). Defined.
Definition new_shift G P n D i t k (H:derives G (conditions P)) (HK:derives G (Le k n))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D]))
  (HL:derives G (fact (src_table P) (Succ (src_bound P)) Lookup [D;i;t])) :
  derives G (ArithmeticShiftOutputSyntax.certificate (shift_bound P) (shift_table P) n k t).
Proof.
  eapply ArithmeticShiftTotality.shift_total;[exact (scope_original G P H)|exact (shift_original G P H)|exact (shift_capacity G P H)|exact HK|].
  exact (ArithmeticLookupScope.scope_lookup G _ _ _ _ n D i t (scope_capacity G P H) (source_original G P H) (scope_original G P H) HD HL).
Defined.
Definition triple_bound G op M a b c (HA:derives G (Le a M)) (HB:derives G (Le b M)) (HC:derives G (Le c M)) :
  derives G (Le (invoke op [a;b;c]) (invoke op [M;M;M])).
Proof. apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HA|apply pair_monotone;[exact HB|apply pair_monotone;[exact HC|apply reflexive]]]]. Defined.
Definition shift_field G P xs i (H:derives G (conditions P))
  (HF:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift xs)) :
  derives G (Le (nth i xs Zero) (context_bound P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G _ _ Shift xs i HF)|exact (context_capacity G P H)]. Defined.
Definition lookup_head G P n D E k i j t u (H:derives G (conditions P))
  (HE:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E]))
  (HL:derives G (fact (src_table P) (Succ (src_bound P)) Lookup [D;i;t]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u]))
  (HJ:derives G (bump k i j)) : derives G (Le (invoke Lookup [E;j;u]) (target_bound P)).
Proof.
  eapply transitive;[|exact (target_capacity G P H)].
  eapply transitive;[|eapply transitive;[apply extend_right|apply extend_left]].
  apply triple_bound.
  - apply reflects;exact (field_bound G _ _ Context [Succ n;E] 1 HE).
  - eapply transitive;[exact (ArithmeticIndexBumpTotality.upper G k i j HJ)|].
    eapply transitive;[apply successor_monotone,reflects;exact (field_bound G _ _ Lookup [D;i;t] 1 HL)|exact (source_successor_context G P H)].
  - exact (shift_field G P [k;t;u] 2 H HS).
Defined.
Definition shift_head G P k a b (H:derives G (conditions P))
  (HK:derives G (Le k (context_bound P))) (HA:derives G (Le a (context_bound P)))
  (HB:derives G (Le b (context_bound P))) : derives G (Le (invoke Shift [k;a;b]) (target_bound P)).
Proof.
  eapply transitive;[|exact (target_capacity G P H)].
  eapply transitive;[|eapply transitive;apply extend_left].
  apply triple_bound;assumption.
Defined.
Definition ordered_square G P j t a b u (H:derives G (conditions P))
  (H1:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [j;t;a]))
  (H2:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ j;b;u]))
  (H3:derives G (fact (src_table P) (Succ (src_bound P)) Shift [Zero;t;b])) :
  derives G (fact (target_table P) (Succ (target_bound P)) Shift [Zero;a;u]).
Proof.
  eapply ArithmeticShiftReverseCompletion.shift_complete;[exact (target_original G P H)|apply zero|
    exact (shifted_fact G P Shift _ H H1)|exact (shifted_fact G P Shift _ H H2)|exact (old_fact G P Shift _ H H3)|].
  apply (shift_head G P Zero a u H);[apply zero|exact (shift_field G P [j;t;a] 2 H H1)|exact (shift_field G P [Succ j;b;u] 2 H H2)].
Defined.
End ArithmeticLookupShiftCarrier.
Print Assumptions ArithmeticLookupShiftCarrier.new_shift.
Print Assumptions ArithmeticLookupShiftCarrier.lookup_head.
Print Assumptions ArithmeticLookupShiftCarrier.ordered_square.
