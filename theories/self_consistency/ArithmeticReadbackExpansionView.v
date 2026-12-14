(** Compare normal readback after a known weak step. Weak-head functionality
    identifies the intermediate terms; the smaller continuation certificate
    then supplies the actual readback comparison deduction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticWeakFunctionality ArithmeticReadbackFunctionSyntax ArithmeticReadbackExpansionClashes.
Module ArithmeticReadbackExpansionView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticWeakFunctionality.ArithmeticWeakFunctionality
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax.
Definition expand_agrees G V W R T k t w s q u e v
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HU:derives G (one_at true V T (Succ V) q))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;t;w;s]))
  (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadN [k;s;q;u])) :
  branch read_expand G V R (Succ W) T (Succ V) (query ReadN [k;t;e;v]) (Eq u v).
Proof.
  pose proof (push 6 V G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push 6 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 6 V G _ HU) as Hunique;unfold raise in Hunique;rewrite one_rename in Hunique.
  pose proof (push 6 V G _ HF) as Hweak;unfold raise in Hweak;rewrite fact_rename in Hweak;cbn [map] in Hweak.
  pose proof (push 6 V G _ HN) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal;cbn [map] in Hnormal.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C read_expand R (Succ W) T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;e;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_expand R (Succ W) T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;e;v] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C read_expand R (Succ W) T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;e;v] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C read_expand R (Succ W) T (Succ V) (query ReadN [k;t;e;v])
      0 (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HS1;
    pose proof (recursive_premise C read_expand R (Succ W) T (Succ V) (query ReadN [k;t;e;v])
      1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS2;
    assert (HE:derives C (Eq (up 6 s) (Var 5)))
  end.
  { eapply weak_unique;[apply under;exact Hsource|apply under;exact Hmodel|apply under;exact Hweak|].
    eapply transport;[|exact HS1].
    split;[exact Hscope|split;[exact HI|]].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]. }
  eapply transitivity;[|exact HO].
  eapply use_one;[apply under;exact Hunique|apply under;exact Hnormal|].
  eapply transport;[|exact HS2].
  split;[exact Hscope|split;[apply symmetry;exact HE|]].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition normal_against_expansion G V W R T k t w s q u e v
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HU:derives G (one_at true V T (Succ V) q))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;t;w;s]))
  (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadN [k;s;q;u]))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadN [k;t;e;v])) : derives G (Eq u v).
Proof.
  eapply cases;[|exact HM|exact HK].
  split;[exact (ArithmeticReadbackExpansionClashes.atomic_impossible G V R (Succ W) T k t w s e v _ HM HF)|].
  split;[exact (ArithmeticReadbackExpansionClashes.lambda_impossible G V R (Succ W) T k t w s e v _ HM HF)|].
  split;[exact (expand_agrees G V W R T k t w s q u e v HL HM HU HF HN)|exact tt].
Defined.
End ArithmeticReadbackExpansionView.
Print Assumptions ArithmeticReadbackExpansionView.normal_against_expansion.
