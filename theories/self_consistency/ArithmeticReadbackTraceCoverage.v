(** Complete bounded certificate induction: every accepted original normal
    or atomic readback has the SAME literal bounded trace. No trace coverage
    hypothesis is used; the supplied envelope bounds the old actual fields. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticReadbackTraceBounds ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticBinaryConstructors
  ArithmeticRelativeHornCases ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax
  ArithmeticReadbackTraceCoverageSyntax ArithmeticReadbackTraceProgram ArithmeticReadbackTraceCarrier ArithmeticReadbackTraceCoverageSteps.
Module ArithmeticReadbackTraceCoverage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackTraceCoverageSyntax.ArithmeticReadbackTraceCoverageSyntax
  ArithmeticReadbackTraceCarrier.ArithmeticReadbackTraceCarrier ArithmeticReadbackTraceCoverageSteps.ArithmeticReadbackTraceCoverageSteps.
Definition point_step G normal V W R m T U e k t d v
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (ArithmeticReadbackTraceProgram.model W T (Succ V) U))
  (HE:derives G (envelope e V)) (HC:derives G (Le (limit V e) W)) (HP:derives G (before (property V W T U e) d))
  (HF:derives G (fact T (Succ V) (op normal) [k;t;d;v])) :
  derives G (ArithmeticReadbackTraceProgram.fact W U normal e k t d v).
Proof.
  pose proof (actual_head G normal V W T e k t d v HC HF) as HB.
  assert (BG:derives G (ArithmeticReadbackTraceBounds.bounds e k t v)).
  { apply and_intro;[|apply and_intro];eapply smaller;
    first [apply reflects;exact (field_bound G T (Succ V) (slot (op normal)) [k;t;d;v] 0 HF)|
     apply reflects;exact (field_bound G T (Succ V) (slot (op normal)) [k;t;d;v] 1 HF)|
     apply reflects;exact (field_bound G T (Succ V) (slot (op normal)) [k;t;d;v] 3 HF)|exact HE]. }
  destruct normal.
  - eapply cases;[|exact HL|exact HF].
    split;[exact (atomic_step G V W R m T U e k t d v HM HP HB)|].
    split;[exact (node_step G LamNode V W R m T U e k t d v HM HP BG HB)|].
    split;[exact (expansion_step G V W R m T U e k t d v HM HP HE HB)|exact tt].
  - eapply cases;[|exact HL|exact HF].
    split;[exact (leaf_step G false V W R m T U e k t d v HM BG HF HB)|].
    split;[exact (leaf_step G true V W R m T U e k t d v HM BG HF HB)|].
    split;[exact (node_step G PiNode V W R m T U e k t d v HM HP BG HB)|].
    split;[exact (node_step G AppNode V W R m T U e k t d v HM HP BG HB)|exact tt].
Defined.
Definition at_step G normal V W R m T U e d
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (ArithmeticReadbackTraceProgram.model W T (Succ V) U))
  (HE:derives G (envelope e V)) (HC:derives G (Le (limit V e) W)) (HP:derives G (before (property V W T U e) d)) :
  derives G (one_at normal V W T U e d).
Proof.
  pose proof (push 3 V G _ HL) as Hsource;unfold raise in Hsource;rewrite model_rename in Hsource.
  pose proof (push 3 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite ArithmeticReadbackTraceProgram.model_rename in Hmodel.
  pose proof (push 3 V G _ HE) as Henv;unfold raise in Henv;rewrite envelope_rename in Henv.
  pose proof (push 3 V G _ HC) as Hcapacity;unfold raise in Hcapacity;cbn [rename_formula] in Hcapacity;rewrite limit_rename in Hcapacity.
  pose proof (push 3 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
  eapply (point_step _ normal);[relax Hsource|relax Hmodel|relax Henv|relax Hcapacity|relax Hprior|apply here].
Defined.
Definition all_traced G V W R m T U e
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (ArithmeticReadbackTraceProgram.model W T (Succ V) U))
  (HE:derives G (envelope e V)) (HC:derives G (Le (limit V e) W)) : derives G (All (property V W T U e)).
Proof.
  apply course_of_values;[apply both_bounded|].
  pose proof (renaming _ _ S HL) as Hsource;rewrite model_rename in Hsource.
  pose proof (renaming _ _ S HM) as Hmodel;rewrite ArithmeticReadbackTraceProgram.model_rename in Hmodel.
  pose proof (renaming _ _ S HE) as Henv;rewrite envelope_rename in Henv.
  pose proof (renaming _ _ S HC) as Hcapacity;cbn [rename_formula] in Hcapacity;rewrite limit_rename in Hcapacity.
  apply all_intro,imp_intro.
  match goal with |-derives ?C _=>
    assert (HP:derives C (before (property (shift_term V) (shift_term W) (shift_term T) (shift_term U) (shift_term e)) (Var 0)))
      by (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V W T U e));apply here)
  end.
  apply and_intro;eapply at_step;
    [apply under;exact Hsource|apply under;exact Hmodel|apply under;exact Henv|apply under;exact Hcapacity|exact HP|
     apply under;exact Hsource|apply under;exact Hmodel|apply under;exact Henv|apply under;exact Hcapacity|exact HP].
Defined.
Definition readback_trace G normal V W R m T U e k t d v
  (HL:derives G (model V R m T (Succ V))) (HM:derives G (ArithmeticReadbackTraceProgram.model W T (Succ V) U))
  (HE:derives G (envelope e V)) (HC:derives G (Le (limit V e) W))
  (HF:derives G (fact T (Succ V) (op normal) [k;t;d;v])) :
  derives G (ArithmeticReadbackTraceProgram.fact W U normal e k t d v).
Proof.
  pose proof (all_elim G _ d (all_traced G V W R m T U e HL HM HE HC)) as H;rewrite property_inst in H.
  eapply (use_one _ normal);[|exact HF].
  destruct normal;[eapply and_left|eapply and_right];exact H.
Defined.
End ArithmeticReadbackTraceCoverage.
Print Assumptions ArithmeticReadbackTraceCoverage.all_traced.
Print Assumptions ArithmeticReadbackTraceCoverage.readback_trace.
