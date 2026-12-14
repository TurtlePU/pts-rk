(** No normal or atomic input admits a weak-head target. The joint
    smaller-source induction is discharged inside the original EA calculus. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax ArithmeticNormalReadSyntax ArithmeticNormalWeakSteps.
Module ArithmeticNormalWeakExclusion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticNormalReadSyntax.ArithmeticNormalReadSyntax ArithmeticNormalWeakSteps.ArithmeticNormalWeakSteps.
Definition point_step G normal V R m T n t d u (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property WeakExclusion V T (Succ V)) t))
  (HF:derives G (fact T (Succ V) (normal_op normal) [n;t]))
  (HK:derives G (fact T (Succ V) WeakTarget [n;t;d;u])) : derives G Bot.
Proof.
  eapply cases;[|exact HM|exact HK].
  split;[exact (clause_step G true normal V R m T n t d u HM HP HF)|].
  split;[exact (clause_step G false normal V R m T n t d u HM HP HF)|exact tt].
Defined.
Definition at_step G normal V R m T t (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property WeakExclusion V T (Succ V)) t)) :
  derives G (at_code WeakExclusion normal V T (Succ V) t).
Proof.
  pose proof (push 3 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply (point_step _ normal);[relax Hmodel|relax Hprior|apply under,here|apply here].
Defined.
Definition all_excluded G V R m T (HM:derives G (model V R m T (Succ V))) :
  derives G (All (property WeakExclusion V T (Succ V))).
Proof.
  apply course_of_values;[apply joint_bounded|].
  pose proof (renaming _ _ S HM) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro.
  match goal with |-derives ?C _=>assert (HP:derives C
    (before (property WeakExclusion (shift_term V) (shift_term T) (Succ (shift_term V))) (Var 0))) by
    (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property WeakExclusion V T (Succ V)));apply here) end.
  apply and_intro;eapply at_step;
    [apply under;exact Hmodel|exact HP|apply under;exact Hmodel|exact HP].
Defined.
Definition normal_no_weak G normal V R m T n t d u (HM:derives G (model V R m T (Succ V)))
  (HF:derives G (fact T (Succ V) (normal_op normal) [n;t]))
  (HK:derives G (fact T (Succ V) WeakTarget [n;t;d;u])) : derives G Bot.
Proof.
  pose proof (all_elim G _ t (all_excluded G V R m T HM)) as H;rewrite property_inst in H.
  eapply (use_at _ WeakExclusion normal);[|exact HF|exact HK].
  destruct normal;[exact (and_right _ _ _ H)|exact (and_left _ _ _ H)].
Defined.
End ArithmeticNormalWeakExclusion.
Print Assumptions ArithmeticNormalWeakExclusion.all_excluded.
Print Assumptions ArithmeticNormalWeakExclusion.normal_no_weak.
