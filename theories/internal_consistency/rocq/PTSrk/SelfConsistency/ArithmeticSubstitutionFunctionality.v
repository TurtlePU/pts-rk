(** Full functionality of the ORIGINAL Substitute relation as actual EA
    deductions. Bounded strong induction covers every cutoff and replacement;
    full Shift functionality discharges the binder's replacement comparison. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticBinaryConstructors ArithmeticSubstitutionFunctionSyntax
  ArithmeticSubstitutionLeafSteps ArithmeticSubstitutionBinarySteps.
Module ArithmeticSubstitutionFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionFunctionSyntax.ArithmeticSubstitutionFunctionSyntax
  ArithmeticSubstitutionLeafSteps.ArithmeticSubstitutionLeafSteps ArithmeticSubstitutionBinarySteps.ArithmeticSubstitutionBinarySteps.
Lemma four t : shift_term (shift_term (shift_term (shift_term t)))=up 4 t.
Proof. unfold shift_term,up;rewrite !rename_term_comp;reflexivity. Qed.
Definition point_step G W T k w x u v (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) x))
  (HF:derives G (fact T (Succ W) Substitute [k;w;x;u]))
  (HK:derives G (fact T (Succ W) Substitute [k;w;x;v])) : derives G (Eq u v).
Proof.
  eapply checker;[|exact HL|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application]
    G W T (Succ W) (invoke Substitute [k;w;x;u]) (Eq u v)).
  split;[exact (sort_step G W T k w x u v HL HK)|].
  split;[exact (variable_step subst_below (unary TVar (Var 2)) G W T k w x u v eq_refl HL HF HK)|].
  split;[exact (variable_step subst_selected (Var 1) G W T k w x u v eq_refl HL HF HK)|].
  split;[exact (variable_step subst_above (unary TVar (Var 3)) G W T k w x u v eq_refl HL HF HK)|].
  split;[exact (node_step G PiNode W T k w x u v HL HP HK)|].
  split;[exact (node_step G LamNode W T k w x u v HL HP HK)|].
  split;[exact (node_step G AppNode W T k w x u v HL HP HK)|exact tt].
Defined.
Definition at_step G W T x (HL:derives G (model W T (Succ W)))
  (HP:derives G (before (property W T (Succ W)) x)) : derives G (at_code W T (Succ W) x).
Proof.
  pose proof (push 4 W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 4 W G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  unfold at_code,at_cutoff,unique;rewrite !four.
  apply all_intro,imp_intro,all_intro,imp_intro,all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax Hmodel|relax Hprior|apply under,here|apply here].
Defined.
Definition all_unique G W T (HL:derives G (model W T (Succ W))) :
  derives G (All (property W T (Succ W))).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HL) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro;apply at_step;[apply under;exact Hmodel|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T (Succ W))) end.
  apply here.
Defined.
Definition substitution_unique G W T k w x u v (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Substitute [k;w;x;u]))
  (HK:derives G (fact T (Succ W) Substitute [k;w;x;v])) : derives G (Eq u v).
Proof.
  pose proof (all_elim G _ x (all_unique G W T HL)) as HU;rewrite property_inst in HU.
  eapply at_unique;[exact HU|exact HF|exact HK].
Defined.
End ArithmeticSubstitutionFunctionality.
Print Assumptions ArithmeticSubstitutionFunctionality.all_unique.
Print Assumptions ArithmeticSubstitutionFunctionality.substitution_unique.
