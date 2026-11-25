(** Joint functionality of normal and atomic readback, with certificate-code
    induction discharged inside the original EA deduction system. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticBinaryConstructors
  ArithmeticRelativeHornCases ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax
  ArithmeticReadbackLeafSteps ArithmeticReadbackNodeSteps ArithmeticReadbackNormalSteps.
Module ArithmeticReadbackFunctionality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackLeafSteps.ArithmeticReadbackLeafSteps
  ArithmeticReadbackNodeSteps.ArithmeticReadbackNodeSteps ArithmeticReadbackNormalSteps.ArithmeticReadbackNormalSteps.
Definition point_step G normal V W R T k t d e u v (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V))) (HP:derives G (before (property V T (Succ V)) d))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (op normal) [k;t;d;u]))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (op normal) [k;t;e;v])) : derives G (Eq u v).
Proof.
  destruct normal.
  - eapply cases;[|exact HM|exact HF].
    split;[exact (atomic_step G V R (Succ W) T k t d e u v HM HP HK)|].
    split;[exact (node_step G LamNode V R (Succ W) T k t d e u v HM HP HK)|].
    split;[exact (expansion_step G V W R T k t d e u v HL HM HP HK)|exact tt].
  - eapply cases;[|exact HM|exact HF].
    split;[exact (leaf_step G false V R (Succ W) T k t d e u v HM HK)|].
    split;[exact (leaf_step G true V R (Succ W) T k t d e u v HM HK)|].
    split;[exact (node_step G PiNode V R (Succ W) T k t d e u v HM HP HK)|].
    split;[exact (node_step G AppNode V R (Succ W) T k t d e u v HM HP HK)|exact tt].
Defined.
Definition at_step G normal V W R T d (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V))) (HP:derives G (before (property V T (Succ V)) d)) :
  derives G (one_at normal V T (Succ V) d).
Proof.
  pose proof (push 5 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 5 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply (point_step _ normal);[relax Hsource|relax Hmodel|relax Hprior|apply under,here|apply here].
Defined.
Definition all_unique G V W R T (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V))) : derives G (All (property V T (Succ V))).
Proof.
  apply course_of_values;[apply both_bounded|].
  pose proof (renaming _ _ S HL) as Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (renaming _ _ S HM) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro.
  match goal with |-derives ?C _=>
    assert (HP:derives C (before (property (shift_term V) (shift_term T) (Succ (shift_term V))) (Var 0)))
      by (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V T (Succ V)));apply here)
  end.
  apply and_intro;eapply at_step;[apply under;exact Hsource|apply under;exact Hmodel|exact HP|
    apply under;exact Hsource|apply under;exact Hmodel|exact HP].
Defined.
Definition readback_unique G normal V W R T k t d e u v
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V)))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (op normal) [k;t;d;u]))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) (op normal) [k;t;e;v])) : derives G (Eq u v).
Proof.
  pose proof (all_elim G _ d (all_unique G V W R T HL HM)) as H;rewrite property_inst in H.
  eapply (use_one _ normal);[|exact HF|exact HK].
  destruct normal;[eapply and_left|eapply and_right];exact H.
Defined.
End ArithmeticReadbackFunctionality.
Print Assumptions ArithmeticReadbackFunctionality.all_unique.
Print Assumptions ArithmeticReadbackFunctionality.readback_unique.
