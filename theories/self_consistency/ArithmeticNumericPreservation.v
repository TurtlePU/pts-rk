(** Actual EA preservation deductions for the numeric-code invariant across
    ALL 81 original checker clauses, followed by original-trace soundness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticAdditionOrder ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticHornProofs
  ArithmeticQuantifierBlocks ArithmeticClauseInvariant ArithmeticTraceInvariant ArithmeticProgramTrace ArithmeticTraceSyntax
  ArithmeticNumericInvariant ArithmeticCallBounds.
Module ArithmeticNumericPreservation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticTraceInvariant.ArithmeticTraceInvariant
  ArithmeticProgramTrace.ArithmeticProgramTrace ArithmeticTraceSyntax.ArithmeticTraceSyntax
  ArithmeticNumericInvariant.ArithmeticNumericInvariant ArithmeticCallBounds.ArithmeticCallBounds.
Definition generalize n A (H:derives [] A) : derives [] (alls n A).
Proof. induction n;[exact H|apply all_intro;exact IHn]. Defined.
Definition close_law c (H:derives [] (local_law invariant c)) : derives [] (clause_law invariant c).
Proof. unfold clause_law,parameters;rewrite invariant_parameters;apply generalize;exact H. Defined.
Definition other_law op xs ps gs (HP:opcode_number op<>opcode_number Positive)
  (HN:opcode_number op<>opcode_number Natural) : derives [] (clause_law invariant (make op xs ps gs)).
Proof. apply close_law,imp_intro,imp_intro;apply other_intro;assumption. Defined.
Definition positive_one_law : derives [] (clause_law invariant positive_one).
Proof. apply close_law,imp_intro,imp_intro;apply positive_intro,reflexive. Defined.
Definition positive_even_law : derives [] (clause_law invariant positive_even).
Proof.
  apply close_law,imp_intro,imp_intro,positive_intro.
  match goal with |-derives ?G _=>assert (H:derives G (Le (Var 1) (Var 0)))
    by (apply positive_bound;eapply and_left;apply here) end.
  eapply transitive;[apply ArithmeticAdditionOrder.monotone;exact H|].
  apply forget_successor,double_right,successor_monotone,zero.
Defined.
Definition positive_odd_law : derives [] (clause_law invariant positive_odd).
Proof.
  apply close_law,imp_intro,imp_intro,positive_intro.
  match goal with |-derives ?G _=>assert (H:derives G (Le (Var 1) (Var 0)))
    by (apply positive_bound;eapply and_left;apply here) end.
  eapply transitive;[apply successor_monotone,ArithmeticAdditionOrder.monotone;exact H|].
  apply double_right,successor_monotone,zero.
Defined.
Definition natural_zero_law : derives [] (clause_law invariant natural_zero).
Proof. apply close_law,imp_intro,imp_intro;apply natural_intro,reflexive. Defined.
Definition natural_positive_law : derives [] (clause_law invariant natural_positive).
Proof. apply close_law,imp_intro,imp_intro;apply natural_intro,positive_bound;eapply and_left;apply here. Defined.
Definition program_preserves : derives [] (program_law invariant ArithmeticCheckerRules.program).
Proof.
  unfold program_law,ArithmeticCheckerRules.program,primitives,rules,all_tags;cbn [List.app map formulas].
  repeat apply and_intro;try apply eq_reflexivity;
    try apply positive_one_law;try apply positive_even_law;try apply positive_odd_law;
    try apply natural_zero_law;try apply natural_positive_law.
  all: apply other_law;discriminate.
Defined.
Definition positive_trace_bound G x y (H:derives G (functional (trace ArithmeticCheckerRules.program (invoke Positive [x;y])))) :
  derives G (Le y x).
Proof. apply positive_bound;eapply trace_eliminate;
  [exact invariant_bounded|apply closed;exact program_preserves|exact H]. Defined.
Definition natural_trace_bound G x y (H:derives G (functional (trace ArithmeticCheckerRules.program (invoke Natural [x;y])))) :
  derives G (Le y x).
Proof. apply natural_bound;eapply trace_eliminate;
  [exact invariant_bounded|apply closed;exact program_preserves|exact H]. Defined.
End ArithmeticNumericPreservation.
Print Assumptions ArithmeticNumericPreservation.program_preserves.
Print Assumptions ArithmeticNumericPreservation.positive_trace_bound.
Print Assumptions ArithmeticNumericPreservation.natural_trace_bound.
