(** The atomic and expansion clauses of joint readback uniqueness.
    Each recursive use is justified by a strict subcertificate bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticInductionSyntax
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax ArithmeticReadbackAtomicView ArithmeticReadbackExpansionView.
Module ArithmeticReadbackNormalSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPairDeductions.ArithmeticPairDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax
  ArithmeticReadbackAtomicView.ArithmeticReadbackAtomicView ArithmeticReadbackExpansionView.ArithmeticReadbackExpansionView.
Definition atomic_step G V R m T k t d e u v (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property V T (Succ V)) d))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadN [k;t;e;v])) :
  branch read_atomic G V R m T (Succ V) (query ReadN [k;t;d;u]) (Eq u v).
Proof.
  pose proof (push 4 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 4 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 4 V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;u] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;u] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;u] 2 eq_refl (here _ _)) as HC;
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;d;u] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C read_atomic R m T (Succ V) (query ReadN [k;t;d;u])
      0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  eapply transitivity;[apply symmetry;exact HO|].
  eapply normal_against_atomic;[apply under;exact Hmodel| |exact HS|].
  - eapply prior_one;[apply under;exact Hprior|eapply right_equality;[exact HC|apply right_bound]].
  - eapply transport;[|apply under;exact Hother].
    split;[apply symmetry;exact Hscope|split;[apply symmetry;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition expansion_step G V W R T k t d e u v
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V)))
  (HP:derives G (before (property V T (Succ V)) d))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadN [k;t;e;v])) :
  branch read_expand G V R (Succ W) T (Succ V) (query ReadN [k;t;d;u]) (Eq u v).
Proof.
  pose proof (push 6 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 6 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 6 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 6 V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C read_expand R (Succ W) T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;u] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_expand R (Succ W) T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;u] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C read_expand R (Succ W) T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;u] 2 eq_refl (here _ _)) as HC;
    pose proof (argument C read_expand R (Succ W) T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;d;u] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C read_expand R (Succ W) T (Succ V) (query ReadN [k;t;d;u])
      0 (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HS1;
    pose proof (recursive_premise C read_expand R (Succ W) T (Succ V) (query ReadN [k;t;d;u])
      1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS2
  end.
  eapply transitivity;[apply symmetry;exact HO|].
  eapply normal_against_expansion;[apply under;exact Hsource|apply under;exact Hmodel| |exact HS1|exact HS2|].
  - eapply prior_one;[apply under;exact Hprior|eapply right_equality;[exact HC|apply second_bound]].
  - eapply transport;[|apply under;exact Hother].
    split;[apply symmetry;exact Hscope|split;[apply symmetry;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticReadbackNormalSteps.
Print Assumptions ArithmeticReadbackNormalSteps.atomic_step.
Print Assumptions ArithmeticReadbackNormalSteps.expansion_step.
