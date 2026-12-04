(** Actual EA construction of identity readback for every normal or
    atomic-normal input, with one fixed explicit auxiliary-model bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax ArithmeticQuoteTotalitySyntax ArithmeticQuoteSteps.
Module ArithmeticNormalQuotation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticQuoteEnvelopes.ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax.ArithmeticQuoteOutputSyntax
  ArithmeticQuoteTotalitySyntax.ArithmeticQuoteTotalitySyntax ArithmeticQuoteSteps.ArithmeticQuoteSteps.
Definition point_step G normal V R m T Z U n t (MS:derives G (model V R m T (Succ V)))
  (MT:derives G (model Z R m U (Succ Z))) (HC:derives G (Le (limit V) Z))
  (HP:derives G (before (property V T Z U) t))
  (HF:derives G (fact T (Succ V) (normal_op normal) [n;t])) : derives G (certificate normal Z U n t).
Proof. destruct normal;[exact (normal_step G V R m T Z U n t MS MT HC HP HF)|
  exact (atomic_step G V R m T Z U n t MS MT HC HP HF)]. Defined.
Definition at_step G normal V R m T Z U t (MS:derives G (model V R m T (Succ V)))
  (MT:derives G (model Z R m U (Succ Z))) (HC:derives G (Le (limit V) Z))
  (HP:derives G (before (property V T Z U) t)) : derives G (at_code normal V T Z U t).
Proof.
  pose proof (push 1 V G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
  pose proof (push 1 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 1 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 1 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
  eapply (point_step _ normal);[relax PS|relax PT|relax PC|relax PP|apply here].
Defined.
Definition all_total G V R m T Z U (MS:derives G (model V R m T (Succ V)))
  (MT:derives G (model Z R m U (Succ Z))) (HC:derives G (Le (limit V) Z)) :
  derives G (All (property V T Z U)).
Proof.
  apply course_of_values;[apply joint_bounded|].
  pose proof (renaming _ _ S MS) as PS;rewrite model_rename in PS.
  pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  apply all_intro,imp_intro.
  match goal with |-derives ?C _=>assert (HP:derives C
    (before (property (shift_term V) (shift_term T) (shift_term Z) (shift_term U)) (Var 0))) by
    (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V T Z U));apply here) end.
  apply and_intro;eapply at_step;
    [apply under;exact PS|apply under;exact PT|apply under;exact PC|exact HP|
     apply under;exact PS|apply under;exact PT|apply under;exact PC|exact HP].
Defined.
Definition quote_normal G normal V R m T Z U n t (MS:derives G (model V R m T (Succ V)))
  (MT:derives G (model Z R m U (Succ Z))) (HC:derives G (Le (limit V) Z))
  (HF:derives G (fact T (Succ V) (normal_op normal) [n;t])) : derives G (certificate normal Z U n t).
Proof.
  pose proof (all_elim G _ t (all_total G V R m T Z U MS MT HC)) as H;rewrite property_inst in H.
  eapply (use_at _ normal);[|exact HF].
  destruct normal;[exact (and_right _ _ _ H)|exact (and_left _ _ _ H)].
Defined.
End ArithmeticNormalQuotation.
Print Assumptions ArithmeticNormalQuotation.all_total.
Print Assumptions ArithmeticNormalQuotation.quote_normal.
