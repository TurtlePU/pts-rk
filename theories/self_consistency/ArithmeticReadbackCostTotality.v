(** Actual EA bounded induction: every accepted original weak readback has
    an expansion-count witness at most its literal certificate code. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticBinaryConstructors
  ArithmeticRelativeHornCases ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax
  ArithmeticReadbackCostSyntax ArithmeticReadbackCostProgram ArithmeticReadbackCostOutput ArithmeticReadbackCostSteps.
Module ArithmeticReadbackCostTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackCostSyntax.ArithmeticReadbackCostSyntax
  ArithmeticReadbackCostOutput.ArithmeticReadbackCostOutput ArithmeticReadbackCostSteps.ArithmeticReadbackCostSteps.
Definition point_step G normal V W R m T U k t d v
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (ArithmeticReadbackCostProgram.model W R m U))
  (HC:derives G (Le (limit V) W)) (HP:derives G (before (property V W T U) d))
  (HF:derives G (fact T (Succ V) (op normal) [k;t;d;v])) :
  derives G (measured W U normal d).
Proof.
  pose proof (reflects G _ _ (field_bound G T (Succ V) (slot (op normal)) [k;t;d;v] 2 HF)) as HB.
  destruct normal.
  - eapply cases;[|exact HL|exact HF].
    split;[exact (atomic_step G V W R m T U k t d v HM HC HP HB)|].
    split;[exact (node_step G LamNode V W R m T U k t d v HM HC HP HB)|].
    split;[exact (expansion_step G V W R m T U k t d v HM HC HP HB)|exact tt].
  - eapply cases;[|exact HL|exact HF].
    split;[exact (leaf_step G false V W R m T U k t d v HM HC HB)|].
    split;[exact (leaf_step G true V W R m T U k t d v HM HC HB)|].
    split;[exact (node_step G PiNode V W R m T U k t d v HM HC HP HB)|].
    split;[exact (node_step G AppNode V W R m T U k t d v HM HC HP HB)|exact tt].
Defined.
Definition at_step G normal V W R m T U d
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (ArithmeticReadbackCostProgram.model W R m U))
  (HC:derives G (Le (limit V) W)) (HP:derives G (before (property V W T U) d)) :
  derives G (one_at normal V W T U d).
Proof.
  pose proof (push 3 V G _ HL) as Hsource;unfold raise in Hsource;rewrite model_rename in Hsource.
  pose proof (push 3 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite ArithmeticReadbackCostProgram.model_rename in Hmodel.
  pose proof (push 3 V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite limit_rename in Hcapacity.
  pose proof (push 3 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
  eapply (point_step _ normal);[relax Hsource|relax Hmodel|relax Hcapacity|relax Hprior|apply here].
Defined.
Definition all_counted G V W R m T U
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (ArithmeticReadbackCostProgram.model W R m U))
  (HC:derives G (Le (limit V) W)) : derives G (All (property V W T U)).
Proof.
  apply course_of_values;[apply both_bounded|].
  pose proof (renaming _ _ S HL) as Hsource;rewrite model_rename in Hsource.
  pose proof (renaming _ _ S HM) as Hmodel;rewrite ArithmeticReadbackCostProgram.model_rename in Hmodel.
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
Definition readback_count G normal V W R m T U k t d v
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (ArithmeticReadbackCostProgram.model W R m U))
  (HC:derives G (Le (limit V) W))
  (HF:derives G (fact T (Succ V) (op normal) [k;t;d;v])) :
  derives G (measured W U normal d).
Proof.
  pose proof (all_elim G _ d (all_counted G V W R m T U HL HM HC)) as H;rewrite property_inst in H.
  eapply (use_one _ normal);[|exact HF].
  destruct normal;[eapply and_left|eapply and_right];exact H.
Defined.
End ArithmeticReadbackCostTotality.
Print Assumptions ArithmeticReadbackCostTotality.all_counted.
Print Assumptions ArithmeticReadbackCostTotality.readback_count.
