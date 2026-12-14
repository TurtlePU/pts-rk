(** Compare a step in function position with another step of the complete
    application. The beta alternative is impossible; the remaining comparison
    consumes only the explicit smaller-source functionality deduction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion ArithmeticWeakFunctionSyntax.
Module ArithmeticWeakFunctionView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticNormalizedInversion.ArithmeticNormalizedInversion
  ArithmeticWeakFunctionSyntax.ArithmeticWeakFunctionSyntax.
Definition beta_impossible G V R m T k f u w g d v (HL:derives G (model V R m T (Succ V)))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;f;w;g])) :
  branch target_beta G V R m T (Succ V) (query WeakTarget [k;binary TApp f u;d;v]) (Eq (binary TApp g u) v).
Proof.
  pose proof (push 7 V G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 7 V G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C target_beta R m T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6]
      [k;binary TApp f u;d;v] 1 eq_refl (here _ _)) as HI
  end.
  cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI.
  eapply weak_no_lambda;[apply under;exact Hmodel|].
  eapply transport;[|apply under;exact Hfact].
  split;[apply eq_reflexivity|split;[apply symmetry;eapply binary_first;exact HI|]].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition function_agrees G V R m T k f u w g d v
  (HU:derives G (at_code V T (Succ V) f))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;f;w;g])) :
  branch target_function G V R m T (Succ V) (query WeakTarget [k;binary TApp f u;d;v]) (Eq (binary TApp g u) v).
Proof.
  pose proof (push 5 V G _ HU) as Hunique;unfold raise in Hunique;rewrite at_rename in Hunique.
  pose proof (push 5 V G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  unfold branch,raise;cbn [rename_formula];rewrite binary_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C target_function R m T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)]
      [k;binary TApp f u;d;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C target_function R m T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)]
      [k;binary TApp f u;d;v] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C target_function R m T (Succ V) (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)]
      [k;binary TApp f u;d;v] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C target_function R m T (Succ V)
      (query WeakTarget [k;binary TApp f u;d;v]) 0 (slot WeakTarget)
      [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
    assert (HE:derives C (Eq (up 5 g) (Var 4)))
  end.
  { eapply use_at;[apply under;exact Hunique|apply under;exact Hfact|].
    eapply transport;[|exact HS].
    split;[exact Hscope|].
    split;[cbn [nth] in HI;unfold up in HI;rewrite binary_rename in HI;eapply binary_first;exact HI|].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]. }
  cbn [nth] in HI,HO;unfold up in HI;rewrite binary_rename in HI.
  eapply transitivity;[apply binary_equal;[exact HE|apply symmetry;eapply binary_second;exact HI]|exact HO].
Defined.
Definition function_value G V R m T k f u w g d v (HL:derives G (model V R m T (Succ V)))
  (HU:derives G (at_code V T (Succ V) f))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;f;w;g]))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;binary TApp f u;d;v])) :
  derives G (Eq (binary TApp g u) v).
Proof.
  eapply cases;[|exact HL|exact HK].
  split;[exact (beta_impossible G V R m T k f u w g d v HL HF)|].
  split;[exact (function_agrees G V R m T k f u w g d v HU HF)|exact tt].
Defined.
End ArithmeticWeakFunctionView.
Print Assumptions ArithmeticWeakFunctionView.function_value.
