(** Fixed scope, insertion and final carriers for constructive substitution
    transport. Serialization and every new Substitute head are budgeted. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds ArithmeticModelCarrier ArithmeticScopeCarrier
  ArithmeticShiftEnvelopes ArithmeticSerializationBounds ArithmeticSerializationCarrier ArithmeticShiftOutputScope.
Module ArithmeticSubstitutionTransportCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Definition limit Z:=Add (ArithmeticSerializationBounds.limit Z) (invoke Substitute [Z;Z;Z;Z]).
Lemma limit_rename Z f : rename_term f (limit Z)=limit (rename_term f Z).
Proof. unfold limit;cbn [rename_term];rewrite ArithmeticSerializationBounds.limit_rename,invoke_rename;reflexivity. Qed.
Lemma limit_subst Z s : subst_term s (limit Z)=limit (subst_term s Z).
Proof. unfold limit;cbn [subst_term];rewrite ArithmeticSerializationBounds.limit_subst,invoke_subst;reflexivity. Qed.
Definition serialization_capacity G Z W (HC:derives G (Le (limit Z) W)) : derives G (Le (ArithmeticSerializationBounds.limit Z) W).
Proof. eapply transitive;[apply extend_right|exact HC]. Defined.
Definition target_capacity G Z W (HC:derives G (Le (limit Z) W)) : derives G (Le Z W).
Proof. eapply transitive;[apply ArithmeticSerializationCarrier.carrier_bound|apply serialization_capacity;exact HC]. Defined.
Definition scope_capacity G B V (HC:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V)) : derives G (Le B V).
Proof. exact (ArithmeticScopeCarrier.carrier_bound G B V HC). Defined.
Definition shift_capacity G V Z (HC:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z)) : derives G (Le V Z).
Proof. eapply transitive;[apply ArithmeticShiftEnvelopes.carrier_bound|exact HC]. Defined.
Definition source_capacity G B V Z (HV:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V))
  (HZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z)) : derives G (Le B Z).
Proof. eapply transitive;[apply scope_capacity;exact HV|apply shift_capacity;exact HZ]. Defined.
Definition source_fact G B R V Z S op xs (MR:derives G (model B R (Succ B))) (MS:derives G (model Z S (Succ Z)))
  (HV:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V)) (HZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
  (HF:derives G (fact R (Succ B) op xs)) : derives G (fact S (Succ Z) op xs).
Proof. apply (ArithmeticModelCarrier.original_fact G B Z R S op xs (source_capacity G B V Z HV HZ) MR MS HF). Defined.
Definition target_fact G Z S W T op xs (MS:derives G (model Z S (Succ Z))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit Z) W)) (HF:derives G (fact S (Succ Z) op xs)) : derives G (fact T (Succ W) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G Z W S T op xs (target_capacity G Z W HC) MS MT HF). Defined.
Definition target_head G Z W j v h x (HC:derives G (Le (limit Z) W))
  (HJ:derives G (Le j Z)) (HV:derives G (Le v Z)) (HH:derives G (Le h Z)) (HX:derives G (Le x Z)) :
  derives G (Le (invoke Substitute [j;v;h;x]) W).
Proof.
  eapply transitive;[|exact HC].
  eapply transitive;[|apply extend_left].
  apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HJ|apply pair_monotone;[exact HV|
    apply pair_monotone;[exact HH|apply pair_monotone;[exact HX|apply reflexive]]]]].
Defined.
Definition replacement_code G V U Z S W T n k u v (MU:derives G (model V U (Succ V)))
  (MS:derives G (model Z S (Succ Z))) (MT:derives G (model W T (Succ W)))
  (HZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z)) (HW:derives G (Le (limit Z) W))
  (HK:derives G (Le k n)) (HU:derives G (fact U (Succ V) Scope [n;u]))
  (HF:derives G (fact S (Succ Z) Shift [k;u;v])) : derives G (fact T (Succ W) Code [v]).
Proof. exact (ArithmeticShiftOutputScope.output_code G V U Z S W T n k u v MU MS MT HZ
  (serialization_capacity G Z W HW) HK HU HF). Defined.
End ArithmeticSubstitutionTransportCarrier.
Print Assumptions ArithmeticSubstitutionTransportCarrier.target_head.
Print Assumptions ArithmeticSubstitutionTransportCarrier.replacement_code.
