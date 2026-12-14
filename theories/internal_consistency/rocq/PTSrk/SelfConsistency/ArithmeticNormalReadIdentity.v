(** Readback of a normal or atomic-normal input is the identity. The joint
    smaller-source induction is discharged inside the original EA calculus. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax ArithmeticNormalReadSyntax ArithmeticNormalReadSteps.
Module ArithmeticNormalReadIdentity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticNormalReadSyntax.ArithmeticNormalReadSyntax ArithmeticNormalReadSteps.ArithmeticNormalReadSteps.
Definition point_step G normal V R m T n t d u (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property ReadIdentity V T (Succ V)) t))
  (HF:derives G (fact T (Succ V) (normal_op normal) [n;t]))
  (HK:derives G (fact T (Succ V) (op normal) [n;t;d;u])) : derives G (Eq t u).
Proof.
  destruct normal.
  - exact (normal_step G V R m T n t d u HM HP HF HK).
  - exact (atomic_step G V R m T n t d u HM HP HF HK).
Defined.
Definition at_step G normal V R m T t (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property ReadIdentity V T (Succ V)) t)) :
  derives G (at_code ReadIdentity normal V T (Succ V) t).
Proof.
  pose proof (push 3 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply (point_step _ normal);[relax Hmodel|relax Hprior|apply under,here|apply here].
Defined.
Definition all_identity G V R m T (HM:derives G (model V R m T (Succ V))) :
  derives G (All (property ReadIdentity V T (Succ V))).
Proof.
  apply course_of_values;[apply joint_bounded|].
  pose proof (renaming _ _ S HM) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro.
  match goal with |-derives ?C _=>assert (HP:derives C
    (before (property ReadIdentity (shift_term V) (shift_term T) (Succ (shift_term V))) (Var 0))) by
    (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property ReadIdentity V T (Succ V)));apply here) end.
  apply and_intro;eapply at_step;
    [apply under;exact Hmodel|exact HP|apply under;exact Hmodel|exact HP].
Defined.
Definition readback_identity G normal V R m T n t d u (HM:derives G (model V R m T (Succ V)))
  (HF:derives G (fact T (Succ V) (normal_op normal) [n;t]))
  (HK:derives G (fact T (Succ V) (op normal) [n;t;d;u])) : derives G (Eq t u).
Proof.
  pose proof (all_elim G _ t (all_identity G V R m T HM)) as H;rewrite property_inst in H.
  eapply (use_at _ ReadIdentity normal);[|exact HF|exact HK].
  destruct normal;[exact (and_right _ _ _ H)|exact (and_left _ _ _ H)].
Defined.
End ArithmeticNormalReadIdentity.
Print Assumptions ArithmeticNormalReadIdentity.all_identity.
Print Assumptions ArithmeticNormalReadIdentity.readback_identity.
