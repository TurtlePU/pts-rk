(** Atomic readback in function position excludes a weak step of the whole
    application, using only the smaller-source exclusion deduction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion ArithmeticQueryPairSyntax.
Module ArithmeticAtomicWeakView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalizedInversion.ArithmeticNormalizedInversion ArithmeticQueryPairSyntax.ArithmeticQueryPairSyntax.
Definition beta_impossible G V R m T k f u a g w v (HL:derives G (model V R m T (Succ V)))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadA [k;f;a;g])) :
  branch target_beta G V R m T (Succ V) (query WeakTarget [k;binary TApp f u;w;v]) Bot.
Proof.
  pose proof (push 7 V G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 7 V G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  unfold branch.
  match goal with |-derives ?C _=>
    pose proof (argument C target_beta R m T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6]
      [k;binary TApp f u;w;v] 1 eq_refl (here _ _)) as HI
  end.
  cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI.
  eapply atomic_no_lambda;[apply under;exact Hmodel|].
  eapply transport;[|apply under;exact Hfact].
  split;[apply eq_reflexivity|split;[apply symmetry;eapply binary_first;exact HI|]].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition function_impossible G V R m T k f u a g w v
  (HU:derives G (at_code Source ReadA WeakTarget Exclusion V T (Succ V) f))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadA [k;f;a;g])) :
  branch target_function G V R m T (Succ V) (query WeakTarget [k;binary TApp f u;w;v]) Bot.
Proof.
  pose proof (push 5 V G _ HU) as Hunique;unfold raise in Hunique;rewrite at_rename in Hunique.
  pose proof (push 5 V G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  unfold branch.
  match goal with |-derives ?C _=>
    pose proof (argument C target_function R m T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)]
      [k;binary TApp f u;w;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C target_function R m T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)]
      [k;binary TApp f u;w;v] 1 eq_refl (here _ _)) as HI;
    pose proof (recursive_premise C target_function R m T (Succ V)
      (query WeakTarget [k;binary TApp f u;w;v]) 0 (slot WeakTarget)
      [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  eapply (use_at _ Source ReadA WeakTarget Exclusion);[apply under;exact Hunique|apply under;exact Hfact|].
  eapply transport;[|exact HS].
  split;[exact Hscope|].
  split;[cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI;eapply binary_first;exact HI|].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition exclude_application G V R m T k f u a g w v (HL:derives G (model V R m T (Succ V)))
  (HU:derives G (at_code Source ReadA WeakTarget Exclusion V T (Succ V) f))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadA [k;f;a;g]))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;binary TApp f u;w;v])) : derives G Bot.
Proof.
  eapply cases;[|exact HL|exact HK].
  split;[exact (beta_impossible G V R m T k f u a g w v HL HF)|].
  split;[exact (function_impossible G V R m T k f u a g w v HU HF)|exact tt].
Defined.
End ArithmeticAtomicWeakView.
Print Assumptions ArithmeticAtomicWeakView.exclude_application.
