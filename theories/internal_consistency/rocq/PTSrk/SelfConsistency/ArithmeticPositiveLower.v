(** Positive values are at least one, by actual induction on the ORIGINAL
    finite checker relation and actual laws for all its clauses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
  ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax
  ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticCallBounds ArithmeticHornProofs
  ArithmeticClauseInvariant ArithmeticNumericPreservation ArithmeticCheckerFacts ArithmeticHornPredicateSoundness
  ArithmeticFiniteRelationInduction ArithmeticFiniteRelationConsequences.
Module ArithmeticPositiveLower.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition positive t:=BAll t (BAll (shift_term t)
  (Imp (Eq (shift_term (shift_term t)) (invoke Positive [Var 1;Var 0])) (Le (Succ Zero) (Var 0)))).
Definition property:=positive (Var 0).
Lemma property_bounded : bounded property.
Proof. unfold property,positive;repeat constructor. Qed.
Lemma positive_subst t s : subst_formula s (positive t)=positive (subst_term s t).
Proof. unfold positive,BAll;cbn [subst_formula subst_term];rewrite invoke_subst,!lift_shift;
  cbn [map subst_term lift_subst];reflexivity. Qed.
Lemma positive_rename t f : rename_formula f (positive t)=positive (rename_term f t).
Proof. unfold positive,BAll;cbn [rename_formula rename_term];rewrite invoke_rename,!rename_shift;
  cbn [map rename_term lift_rename];reflexivity. Qed.
Lemma property_inst t : inst t property=positive t.
Proof. unfold property,inst;rewrite positive_subst;reflexivity. Qed.
Lemma property_parameters f : rename_formula (lift_rename f) property=property.
Proof. unfold property;rewrite positive_rename;reflexivity. Qed.
Definition extract G x y (H:derives G (inst (invoke Positive [x;y]) property)) : derives G (Le (Succ Zero) y).
Proof.
  rewrite property_inst in H;pose proof (all_elim G _ x H) as H1.
  cbn [inst subst_formula subst_term replace_zero] in H1.
  repeat rewrite lift_shift in H1;repeat rewrite instantiate_shift_term in H1.
  pose proof (imp_elim _ _ _ H1 (call_field G Positive [x;y] 0)) as H2.
  pose proof (all_elim G _ y H2) as H3.
  cbn [inst subst_formula subst_term replace_zero] in H3;rewrite !invoke_subst in H3.
  repeat (progress (rewrite ?lift_shift,?instantiate_shift_term in H3;
    cbn [subst_term replace_zero lift_subst shift_term rename_term map] in H3)).
  exact (imp_elim _ _ _ (imp_elim _ _ _ H3 (call_field G Positive [x;y] 1)) (eq_reflexivity G _)).
Defined.
Definition introduce G x y (H:derives G (Le (Succ Zero) y)) : derives G (inst (invoke Positive [x;y]) property).
Proof.
  rewrite property_inst;pose proof (renaming _ _ S (renaming _ _ S H)) as HP.
  apply all_intro,imp_intro,all_intro,imp_intro,imp_intro.
  unfold shift_term;rewrite !invoke_rename;cbn [map rename_term].
  match goal with |-derives (?A::?C) _=>pose proof (here C A) as E end.
  eapply right_equality;[eapply second_argument;exact E|relax HP].
Defined.
Definition other G op xs (H:opcode_number op<>opcode_number Positive) : derives G (inst (invoke op xs) property).
Proof.
  rewrite property_inst;apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,false_elim.
  unfold shift_term;rewrite !invoke_rename.
  eapply different_calls;[exact H|apply here].
Defined.
Definition close_clause c (H:derives [] (local_law property c)) : derives [] (clause_law property c).
Proof. unfold clause_law,parameters;rewrite property_parameters;apply ArithmeticNumericPreservation.generalize;exact H. Defined.
Definition other_clause op xs ps gs (H:opcode_number op<>opcode_number Positive) :
  derives [] (clause_law property (make op xs ps gs)).
Proof. apply close_clause,imp_intro,imp_intro,other;exact H. Defined.
Definition one_clause : derives [] (clause_law property positive_one).
Proof. apply close_clause,imp_intro,imp_intro,introduce,reflexive. Defined.
Definition even_clause : derives [] (clause_law property positive_even).
Proof. apply close_clause,imp_intro,imp_intro,introduce.
  eapply transitive;[eapply extract;eapply and_left;apply here|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition odd_clause : derives [] (clause_law property positive_odd).
Proof. apply close_clause,imp_intro,imp_intro,introduce,successor_monotone,zero. Defined.
Definition program_preserves : derives [] (program_law property ArithmeticCheckerRules.program).
Proof.
  unfold program_law,ArithmeticCheckerRules.program,primitives,rules,all_tags;cbn [List.app map formulas].
  repeat match goal with |- derives _ (And _ _) => apply and_intro end.
  all:lazymatch goal with
  | |- derives _ (clause_law _ positive_one) => apply one_clause
  | |- derives _ (clause_law _ positive_even) => apply even_clause
  | |- derives _ (clause_law _ positive_odd) => apply odd_clause
  | |- derives _ (clause_law _ _) => apply other_clause;discriminate
  | |- derives _ (Eq _ _) => apply eq_reflexivity
  end.
Defined.
Definition positive_lower G W T n x y (HL:derives G (model W T n))
  (HF:derives G (fact T n Positive [x;y])) : derives G (Le (Succ Zero) y).
Proof.
  apply (extract G x y);eapply ArithmeticFiniteRelationConsequences.use_invariant.
  - eapply ArithmeticFiniteRelationInduction.induction;[exact property_bounded|exact HL|].
    apply ArithmeticHornPredicateSoundness.preserve,closed;exact program_preserves.
  - eapply and_left;exact HF.
  - eapply and_right;exact HF.
Defined.
End ArithmeticPositiveLower.
Print Assumptions ArithmeticPositiveLower.program_preserves.
Print Assumptions ArithmeticPositiveLower.positive_lower.
