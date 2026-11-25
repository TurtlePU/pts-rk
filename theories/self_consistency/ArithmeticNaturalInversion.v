(** EA inversion of Natural facts in the actual least model of ALL 81 original
    clauses. The only outcomes are the literal zero clause and a Positive fact. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerRules
  ArithmeticHornProofs ArithmeticClauseInvariant ArithmeticNaturalView ArithmeticMemberPredicate
  ArithmeticNumericPreservation ArithmeticHornConsequence ArithmeticPositiveClosureSyntax
  ArithmeticBoundedHornOperator ArithmeticFiniteHornInversion ArithmeticFiniteComprehension.
Module ArithmeticNaturalInversion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticNaturalView.ArithmeticNaturalView
  ArithmeticHornConsequence.ArithmeticHornConsequence ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticFiniteHornInversion.ArithmeticFiniteHornInversion
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension.
Definition close_clause L c
  (H:forall T,derives [] (local_consequence (invariant T) (ArithmeticMemberPredicate.predicate T) c)) :
  derives [] (clause_consequence (invariant L) (ArithmeticMemberPredicate.predicate L) c).
Proof.
  unfold clause_consequence,parameters;rewrite invariant_parameters,ArithmeticMemberPredicate.rename.
  apply ArithmeticNumericPreservation.generalize,H.
Defined.
Definition other_clause L op xs ps gs (H:opcode_number op<>opcode_number Natural) :
  derives [] (clause_consequence (invariant L) (ArithmeticMemberPredicate.predicate L) (make op xs ps gs)).
Proof. apply close_clause;intro T;apply imp_intro,imp_intro;rewrite invariant_instance;apply other,H. Defined.
Definition zero_clause L : derives []
  (clause_consequence (invariant L) (ArithmeticMemberPredicate.predicate L) natural_zero).
Proof. apply close_clause;intro T;apply imp_intro,imp_intro;rewrite invariant_instance;apply zero_case. Defined.
Definition positive_clause L : derives []
  (clause_consequence (invariant L) (ArithmeticMemberPredicate.predicate L) natural_positive).
Proof.
  apply close_clause;intro T;apply imp_intro,imp_intro;rewrite invariant_instance;apply positive_case.
  match goal with |-derives ?G _=>
    assert (D:derives G (inst (invoke Positive [Var 0;Var 1]) (ArithmeticMemberPredicate.predicate T)))
      by (eapply and_left;apply here) end.
  rewrite ArithmeticMemberPredicate.instance in D;exact D.
Defined.
Definition program_view L : derives []
  (program_consequence (invariant L) (ArithmeticMemberPredicate.predicate L) ArithmeticCheckerRules.program).
Proof.
  unfold program_consequence,ArithmeticCheckerRules.program,primitives,rules,all_tags;cbn [List.app map formulas].
  repeat match goal with |- derives _ (And _ _) => apply and_intro end.
  all:lazymatch goal with
  | |- derives _ (clause_consequence _ _ natural_zero) => apply zero_clause
  | |- derives _ (clause_consequence _ _ natural_positive) => apply positive_clause
  | |- derives _ (clause_consequence _ _ _) => apply other_clause;discriminate
  | |- derives _ (Eq _ _) => apply eq_reflexivity
  end.
Defined.
Definition natural_invert G L W x y
  (HL:derives G (least (operator ArithmeticCheckerRules.program (shift_term W)) L (Succ W)))
  (HX:derives G (Le (Succ (invoke Natural [x;y])) (Succ W)))
  (HM:derives G (member L (invoke Natural [x;y]))) :
  derives G (Or (And (Eq x Zero) (Eq y Zero)) (member L (invoke Positive [x;y]))).
Proof.
  apply use_view.
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (invariant_instance L (invoke Natural [x;y]))) end.
  eapply member_consequence;[exact HL|apply ArithmeticOrderDeductions.closed;apply program_view|exact HX|exact HM].
Defined.
End ArithmeticNaturalInversion.
Print Assumptions ArithmeticNaturalInversion.program_view.
Print Assumptions ArithmeticNaturalInversion.natural_invert.
