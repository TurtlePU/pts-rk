(** Full normality of both arithmetic readback relations, with bounded
    certificate induction discharged. The stated carrier polynomial bounds
    every constructed normal-form query. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticBinaryConstructors
  ArithmeticRelativeHornCases ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax
  ArithmeticReadbackImageSyntax ArithmeticNormalCarrier ArithmeticReadbackNormalityLeaves ArithmeticReadbackNormalityNodes ArithmeticReadbackNormalitySteps.
Module ArithmeticReadbackNormality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticNormalCarrier.ArithmeticNormalCarrier ArithmeticReadbackNormalityLeaves.ArithmeticReadbackNormalityLeaves
  ArithmeticReadbackNormalityNodes.ArithmeticReadbackNormalityNodes ArithmeticReadbackNormalitySteps.ArithmeticReadbackNormalitySteps.
Definition point_step G normal V W R m T U k t d v
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (model W R m U (Succ W)))
  (HC:derives G (Le (limit V) W)) (HP:derives G (before (property V W T U) d))
  (HF:derives G (fact T (Succ V) (op normal) [k;t;d;v])) :
  derives G (fact U (Succ W) (normal_op normal) [k;v]).
Proof.
  pose proof (image_bound G normal V W T k t d v HC HF) as HB.
  destruct normal.
  - eapply cases;[|exact HL|exact HF].
    split;[exact (atomic_step G V W R m T U k t d v HM HP HB)|].
    split;[exact (node_step G LamNode V W R m T U k t d v HM HP HB)|].
    split;[exact (expansion_step G V W R m T U k t d v HP)|exact tt].
  - eapply cases;[|exact HL|exact HF].
    split;[exact (leaf_step G false V W R m T U k t d v HM HB)|].
    split;[exact (leaf_step G true V W R m T U k t d v HM HB)|].
    split;[exact (node_step G PiNode V W R m T U k t d v HM HP HB)|].
    split;[exact (node_step G AppNode V W R m T U k t d v HM HP HB)|exact tt].
Defined.
Definition at_step G normal V W R m T U d
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (model W R m U (Succ W)))
  (HC:derives G (Le (limit V) W)) (HP:derives G (before (property V W T U) d)) :
  derives G (one_at normal V W T U d).
Proof.
  pose proof (push 3 V G _ HL) as Hsource;unfold raise in Hsource;rewrite model_rename in Hsource.
  pose proof (push 3 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite limit_rename in Hcapacity.
  pose proof (push 3 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
  eapply (point_step _ normal);[relax Hsource|relax Hmodel|relax Hcapacity|relax Hprior|apply here].
Defined.
Definition all_normal G V W R m T U
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (model W R m U (Succ W)))
  (HC:derives G (Le (limit V) W)) : derives G (All (property V W T U)).
Proof.
  apply course_of_values;[apply both_bounded|].
  pose proof (renaming _ _ S HL) as Hsource;rewrite model_rename in Hsource.
  pose proof (renaming _ _ S HM) as Hmodel;rewrite model_rename in Hmodel.
  pose proof (renaming _ _ S HC) as Hcapacity;cbn [rename_formula] in Hcapacity;rewrite limit_rename in Hcapacity.
  apply all_intro,imp_intro.
  match goal with |-derives ?C _=>
    assert (HP:derives C (before (property (shift_term V) (shift_term W) (shift_term T) (shift_term U)) (Var 0)))
      by (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V W T U));apply here)
  end.
  apply and_intro;eapply at_step;
    [apply under;exact Hsource|apply under;exact Hmodel|apply under;exact Hcapacity|exact HP|
     apply under;exact Hsource|apply under;exact Hmodel|apply under;exact Hcapacity|exact HP].
Defined.
Definition readback_normal G normal V W R m T U k t d v
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (model W R m U (Succ W)))
  (HC:derives G (Le (limit V) W))
  (HF:derives G (fact T (Succ V) (op normal) [k;t;d;v])) :
  derives G (fact U (Succ W) (normal_op normal) [k;v]).
Proof.
  pose proof (all_elim G _ d (all_normal G V W R m T U HL HM HC)) as H;rewrite property_inst in H.
  eapply (use_one _ normal);[|exact HF].
  destruct normal;[eapply and_left|eapply and_right];exact H.
Defined.
End ArithmeticReadbackNormality.
Print Assumptions ArithmeticReadbackNormality.all_normal.
Print Assumptions ArithmeticReadbackNormality.readback_normal.
