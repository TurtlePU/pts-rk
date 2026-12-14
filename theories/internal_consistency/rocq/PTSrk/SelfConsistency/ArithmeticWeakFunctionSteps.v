(** The two concrete weak-head functionality steps. Beta uses proved ORIGINAL
    substitution functionality; function position uses the smaller-source
    property. No successful normalization or worker run is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSubstitutionFunctionality
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticWeakFunctionSyntax ArithmeticWeakBetaView ArithmeticWeakFunctionView.
Module ArithmeticWeakFunctionSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticSubstitutionFunctionality.ArithmeticSubstitutionFunctionality
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticWeakFunctionSyntax.ArithmeticWeakFunctionSyntax ArithmeticWeakBetaView.ArithmeticWeakBetaView
  ArithmeticWeakFunctionView.ArithmeticWeakFunctionView.
Definition beta_step G V W R T k x d e u v (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (HM:derives G (model V R (Succ W) T (Succ V)))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;x;e;v])) :
  branch target_beta G V R (Succ W) T (Succ V) (query WeakTarget [k;x;d;u]) (Eq u v).
Proof.
  pose proof (push 7 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 7 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 7 V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C target_beta R (Succ W) T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6]
      [k;x;d;u] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C target_beta R (Succ W) T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6]
      [k;x;d;u] 3 eq_refl (here _ _)) as HO;
    pose proof (external_premise C target_beta R (Succ W) T (Succ V) (query WeakTarget [k;x;d;u])
      3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
    assert (HT:derives C (ArithmeticCheckerFacts.fact (up 7 R) (up 7 (Succ W)) Substitute
      [Zero;Var 3;Var 2;up 7 v]))
  end.
  { eapply beta_view;[apply under;exact Hmodel|].
    eapply transport;[|apply under;exact Hother].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]. }
  eapply transitivity;[apply symmetry;exact HO|].
  eapply substitution_unique;[apply under;exact Hsource|exact HS|exact HT].
Defined.
Definition function_step G V R m T k x d e u v (HM:derives G (model V R m T (Succ V)))
  (HP:derives G (before (property V T (Succ V)) x))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;x;e;v])) :
  branch target_function G V R m T (Succ V) (query WeakTarget [k;x;d;u]) (Eq u v).
Proof.
  pose proof (push 5 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 5 V G _ HP) as Hprior;unfold raise in Hprior;rewrite before_rename,property_rename in Hprior.
  pose proof (push 5 V G _ HK) as Hother;unfold raise in Hother;rewrite fact_rename in Hother;cbn [map] in Hother.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C target_function R m T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)]
      [k;x;d;u] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C target_function R m T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)]
      [k;x;d;u] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C target_function R m T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)]
      [k;x;d;u] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C target_function R m T (Succ V) (query WeakTarget [k;x;d;u])
      0 (slot WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  cbn [nth] in Hscope,HI,HO.
  eapply transitivity;[apply symmetry;exact HO|].
  eapply function_value;[apply under;exact Hmodel| |exact HS|].
  - eapply prior_value;[apply under;exact Hprior|eapply right_equality;[exact HI|apply first_bound]].
  - eapply transport;[|apply under;exact Hother].
    split;[apply symmetry;exact Hscope|split;[apply symmetry;exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticWeakFunctionSteps.
Print Assumptions ArithmeticWeakFunctionSteps.beta_step.
Print Assumptions ArithmeticWeakFunctionSteps.function_step.
