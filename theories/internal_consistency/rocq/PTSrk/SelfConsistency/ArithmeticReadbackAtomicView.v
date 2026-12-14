(** Compare an atomic readback with any normal readback of the same input.
    Lambda and expansion alternatives are refuted internally. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion
  ArithmeticAtomicWeakExclusion ArithmeticReadbackFunctionSyntax.
Module ArithmeticReadbackAtomicView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalizedInversion.ArithmeticNormalizedInversion ArithmeticAtomicWeakExclusion.ArithmeticAtomicWeakExclusion
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax.
Definition atomic_agrees G V R m T k t d u e v (HU:derives G (one_at false V T (Succ V) d))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadA [k;t;d;u])) :
  branch read_atomic G V R m T (Succ V) (query ReadN [k;t;e;v]) (Eq u v).
Proof.
  pose proof (push 4 V G _ HU) as Hunique;unfold raise in Hunique;rewrite one_rename in Hunique.
  pose proof (push 4 V G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  unfold branch,raise;cbn [rename_formula].
  match goal with |-derives ?C _=>
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;e;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;e;v] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;e;v] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C read_atomic R m T (Succ V) (query ReadN [k;t;e;v])
      0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  eapply transitivity;[|exact HO].
  eapply use_one;[apply under;exact Hunique|apply under;exact Hfact|].
  eapply transport;[|exact HS].
  split;[exact Hscope|split;[exact HI|]].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition lambda_impossible G V R m T k t d u e v (HM:derives G (model V R m T (Succ V)))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadA [k;t;d;u])) :
  branch read_lambda G V R m T (Succ V) (query ReadN [k;t;e;v]) (Eq u v).
Proof.
  pose proof (push 7 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 7 V G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C read_lambda R m T (Succ V) (slot ReadN)
      [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)]
      [k;t;e;v] 1 eq_refl (here _ _)) as HI
  end.
  eapply atomic_no_lambda;[apply under;exact Hmodel|].
  eapply transport;[|apply under;exact Hfact].
  split;[apply eq_reflexivity|split;[apply symmetry;exact HI|]].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition expand_impossible G V R m T k t d u e v (HM:derives G (model V R m T (Succ V)))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadA [k;t;d;u])) :
  branch read_expand G V R m T (Succ V) (query ReadN [k;t;e;v]) (Eq u v).
Proof.
  pose proof (push 6 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 6 V G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C read_expand R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;e;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_expand R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;e;v] 1 eq_refl (here _ _)) as HI;
    pose proof (recursive_premise C read_expand R m T (Succ V) (query ReadN [k;t;e;v])
      0 (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  eapply atomic_no_weak;[apply under;exact Hmodel|apply under;exact Hfact|].
  eapply transport;[|exact HS].
  split;[exact Hscope|split;[exact HI|]].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition normal_against_atomic G V R m T k t d u e v (HM:derives G (model V R m T (Succ V)))
  (HU:derives G (one_at false V T (Succ V) d))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadA [k;t;d;u]))
  (HK:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ReadN [k;t;e;v])) : derives G (Eq u v).
Proof.
  eapply cases;[|exact HM|exact HK].
  split;[exact (atomic_agrees G V R m T k t d u e v HU HF)|].
  split;[exact (lambda_impossible G V R m T k t d u e v HM HF)|].
  split;[exact (expand_impossible G V R m T k t d u e v HM HF)|exact tt].
Defined.
End ArithmeticReadbackAtomicView.
Print Assumptions ArithmeticReadbackAtomicView.normal_against_atomic.
