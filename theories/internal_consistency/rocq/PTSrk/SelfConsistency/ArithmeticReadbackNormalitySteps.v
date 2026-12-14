(** Atomic and expansion readback preserve normality. The discarded weak
    certificate is irrelevant to this property; the continuation still has a
    strictly smaller literal certificate code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticInductionSyntax
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax ArithmeticNormalConstructors ArithmeticNormalCarrier.
Module ArithmeticReadbackNormalitySteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPairDeductions.ArithmeticPairDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticNormalConstructors.ArithmeticNormalConstructors ArithmeticNormalCarrier.ArithmeticNormalCarrier.
Definition atomic_step G V W R m T U k t d v (HM:derives G (model W R m U (Succ W)))
  (HP:derives G (before (property V W T U) d))
  (HB:derives G (Le (query Normal [k;v]) W)) :
  branch read_atomic G V R m T (Succ V) (query ReadN [k;t;d;v]) (fact U (Succ W) Normal [k;v]).
Proof.
  pose proof (push 4 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 4 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 4 V G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;
    unfold query in Hbound;rewrite invoke_rename in Hbound;cbn [map] in Hbound.
  unfold branch,raise;rewrite fact_rename;cbn [map].
  match goal with |-derives ?C _=>
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 2 eq_refl (here _ _)) as HC;
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;v] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C read_atomic R m T (Succ V) (query ReadN [k;t;d;v])
      0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  eapply (transport _ _ _ _ [Var 0;Var 3]);[split;[exact Hscope|split;[exact HO|exact tt]]|].
  eapply atomic;[apply under;exact Hmodel| |].
  - eapply (use_one _ false);[eapply prior_one;
      [apply under;exact Hprior|eapply right_equality;[exact HC|apply right_bound]]|exact HS].
  - eapply (equal_bound _ true);[exact Hscope|exact HO|apply under;exact Hbound].
Defined.
Definition expansion_step G V W R m T U k t d v (HP:derives G (before (property V W T U) d)) :
  branch read_expand G V R m T (Succ V) (query ReadN [k;t;d;v]) (fact U (Succ W) Normal [k;v]).
Proof.
  pose proof (push 6 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  unfold branch,raise;rewrite fact_rename;cbn [map].
  match goal with |-derives ?C _=>
    pose proof (argument C read_expand R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_expand R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 2 eq_refl (here _ _)) as HC;
    pose proof (argument C read_expand R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;v] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C read_expand R m T (Succ V) (query ReadN [k;t;d;v])
      1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  eapply (transport _ _ _ _ [Var 0;Var 4]);[split;[exact Hscope|split;[exact HO|exact tt]]|].
  eapply (use_one _ true);[eapply prior_one;
    [apply under;exact Hprior|eapply right_equality;[exact HC|apply second_bound]]|exact HS].
Defined.
End ArithmeticReadbackNormalitySteps.
Print Assumptions ArithmeticReadbackNormalitySteps.atomic_step.
Print Assumptions ArithmeticReadbackNormalitySteps.expansion_step.
