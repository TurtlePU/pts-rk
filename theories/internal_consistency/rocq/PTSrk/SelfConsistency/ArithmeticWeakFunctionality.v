(** Weak-head targets are unique inside EA, independently of certificate
    choice. The bounded smaller-source induction is discharged here. The
    literal original substitution model is the only external syntax relation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts
  ArithmeticRelativeHornCases ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticWeakFunctionSyntax ArithmeticWeakFunctionSteps.
Module ArithmeticWeakFunctionality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticWeakFunctionSyntax.ArithmeticWeakFunctionSyntax
  ArithmeticWeakFunctionSteps.ArithmeticWeakFunctionSteps.
Definition point_step G V W R T k x d e u v (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V))) (HP:derives G (before (property V T (Succ V)) x))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;x;d;u]))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;x;e;v])) : derives G (Eq u v).
Proof.
  eapply cases;[|exact HM|exact HF].
  split;[exact (beta_step G V W R T k x d e u v HL HM HK)|].
  split;[exact (function_step G V R (Succ W) T k x d e u v HM HP HK)|exact tt].
Defined.
Definition at_step G V W R T x (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V))) (HP:derives G (before (property V T (Succ V)) x)) :
  derives G (at_code V T (Succ V) x).
Proof.
  pose proof (push 5 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 5 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_step;[relax Hsource|relax Hmodel|relax Hprior|apply under,here|apply here].
Defined.
Definition all_unique G V W R T (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V))) : derives G (All (property V T (Succ V))).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HL) as Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (renaming _ _ S HM) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact Hsource|apply under;exact Hmodel|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V T (Succ V))) end.
  apply here.
Defined.
Definition weak_unique G V W R T k x d e u v (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V)))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;x;d;u]))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;x;e;v])) : derives G (Eq u v).
Proof. pose proof (all_elim G _ x (all_unique G V W R T HL HM)) as H;rewrite property_inst in H;
  exact (use_at G V T x k d e u v H HF HK). Defined.
End ArithmeticWeakFunctionality.
Print Assumptions ArithmeticWeakFunctionality.all_unique.
Print Assumptions ArithmeticWeakFunctionality.weak_unique.
