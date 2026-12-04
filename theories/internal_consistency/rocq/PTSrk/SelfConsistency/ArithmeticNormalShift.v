(** Full original Shift preservation of Normal and AtomicNormal inside
    EA, with the joint smaller-source induction discharged. Every cutoff is
    covered; only the two new-root carrier bounds remain explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticNormalCallBounds
  ArithmeticNormalShiftSyntax ArithmeticNormalShiftAtomic ArithmeticNormalShiftSteps.
Module ArithmeticNormalShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticNormalCallBounds.ArithmeticNormalCallBounds ArithmeticNormalShiftSyntax.ArithmeticNormalShiftSyntax
  ArithmeticNormalShiftAtomic.ArithmeticNormalShiftAtomic ArithmeticNormalShiftSteps.ArithmeticNormalShiftSteps.
Definition point_step G normal V W R T n k t u
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HP:derives G (before (property V W R T) t))
  (HN:derives G (fact T (Succ V) (normal_op normal) [n;t]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ W) Shift [k;t;u]))
  (HB:derives G (Le (invoke Scope [Succ n;u]) W)) (HC:derives G (Le (both_head (Succ n) u) V)) :
  derives G (fact T (Succ V) (normal_op normal) [Succ n;u]).
Proof. destruct normal;
  [exact (normal_step G V W R T n k t u HL HM HP HN HF HB HC)|
   exact (atomic_step G V W R T n k t u HL HM HP HN HF HB HC)]. Defined.
Definition at_step G normal V W R T t
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HP:derives G (before (property V W R T) t)) : derives G (at_code normal V W R T t).
Proof.
  pose proof (push 3 (Add V W) G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 3 (Add V W) G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 (Add V W) G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro,imp_intro.
  eapply (point_step _ normal);[relax Hsource|relax Hmodel|relax Hprior|
    apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_preserved G V W R T
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V))) :
  derives G (All (property V W R T)).
Proof.
  apply course_of_values;[apply joint_bounded|].
  pose proof (renaming _ _ S HL) as Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (renaming _ _ S HM) as Hmodel;rewrite model_rename in Hmodel.
  apply all_intro,imp_intro.
  match goal with |-derives ?Ctx _=>
    assert (HP:derives Ctx (before (property (shift_term V) (shift_term W) (shift_term R) (shift_term T)) (Var 0)))
      by (refine (eq_rect _ (fun A=>derives Ctx A) _ _ (past_property V W R T));apply here)
  end.
  apply and_intro.
  - eapply (at_step _ false);[apply under;exact Hsource|apply under;exact Hmodel|exact HP].
  - eapply (at_step _ true);[apply under;exact Hsource|apply under;exact Hmodel|exact HP].
Defined.
Definition normal_shift G normal V W R T n k t u
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HN:derives G (fact T (Succ V) (normal_op normal) [n;t]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ W) Shift [k;t;u]))
  (HB:derives G (Le (invoke Scope [Succ n;u]) W)) (HC:derives G (Le (both_head (Succ n) u) V)) :
  derives G (fact T (Succ V) (normal_op normal) [Succ n;u]).
Proof.
  pose proof (all_elim G _ t (all_preserved G V W R T HL HM)) as H;rewrite property_inst in H.
  eapply (use_at _ normal);[|exact HN|exact HF|exact HB|exact HC].
  destruct normal;[eapply and_right|eapply and_left];exact H.
Defined.
End ArithmeticNormalShift.
Print Assumptions ArithmeticNormalShift.all_preserved.
Print Assumptions ArithmeticNormalShift.normal_shift.
