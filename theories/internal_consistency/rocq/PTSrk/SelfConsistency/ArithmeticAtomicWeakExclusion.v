(** Full internal exclusion of a weak-head target by an atomic readback.
    Bounded smaller-input induction discharges every recursive obligation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticTreeCodes ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
  ArithmeticRelativeHornCases ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticQueryPairSyntax ArithmeticAtomicWeakSteps.
Module ArithmeticAtomicWeakExclusion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticQueryPairSyntax.ArithmeticQueryPairSyntax ArithmeticAtomicWeakSteps.ArithmeticAtomicWeakSteps.
Definition point_step G V R m T k x d e u v (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property Source ReadA WeakTarget Exclusion V T (Succ V)) x))
  (HF:derives G (fact T (Succ V) ReadA [k;x;d;u]))
  (HK:derives G (fact T (Succ V) WeakTarget [k;x;e;v])) : derives G Bot.
Proof.
  eapply cases;[|exact HM|exact HF].
  split;[eapply (leaf_step G read_sort _ TSort (Var 1) V R m T k x d e u v);
    [reflexivity|reflexivity|reflexivity|exact HM|exact HK]|].
  split;[eapply (leaf_step G read_variable _ TVar (Var 1) V R m T k x d e u v);
    [reflexivity|reflexivity|reflexivity|exact HM|exact HK]|].
  split;[eapply (leaf_step G read_product _ TPi (pair_term (Var 1) (Var 2)) V R m T k x d e u v);
    [reflexivity|reflexivity|reflexivity|exact HM|exact HK]|].
  split;[exact (application_step G V R m T k x d e u v HM HP HK)|exact tt].
Defined.
Definition at_step G V R m T x (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property Source ReadA WeakTarget Exclusion V T (Succ V)) x)) :
  derives G (at_code Source ReadA WeakTarget Exclusion V T (Succ V) x).
Proof.
  pose proof (push 5 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_step;[relax Hmodel|relax Hprior|apply under,here|apply here].
Defined.
Definition all_excluded G V R m T (HM:derives G (model V R m T (Succ V))) :
  derives G (All (property Source ReadA WeakTarget Exclusion V T (Succ V))).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S HM) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact Hmodel|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _
    (past_property Source ReadA WeakTarget Exclusion V T (Succ V))) end.
  apply here.
Defined.
Definition atomic_no_weak G V R m T k x d e u v (HM:derives G (model V R m T (Succ V)))
  (HF:derives G (fact T (Succ V) ReadA [k;x;d;u]))
  (HK:derives G (fact T (Succ V) WeakTarget [k;x;e;v])) : derives G Bot.
Proof. pose proof (all_elim G _ x (all_excluded G V R m T HM)) as H;rewrite property_inst in H;
  exact (use_at G Source ReadA WeakTarget Exclusion V T x d k e u v H HF HK). Defined.
End ArithmeticAtomicWeakExclusion.
Print Assumptions ArithmeticAtomicWeakExclusion.all_excluded.
Print Assumptions ArithmeticAtomicWeakExclusion.atomic_no_weak.
