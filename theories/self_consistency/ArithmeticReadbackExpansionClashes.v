(** A known weak step excludes atomic and lambda normal-readback clauses.
    These are actual deductions using established atomic/weak exclusion and
    the literal absence of lambda weak steps. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticNormalizedInversion ArithmeticAtomicWeakExclusion.
Module ArithmeticReadbackExpansionClashes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticNormalizedInversion.ArithmeticNormalizedInversion
  ArithmeticAtomicWeakExclusion.ArithmeticAtomicWeakExclusion.
Definition atomic_impossible G V R m T k t w s e v B (HM:derives G (model V R m T (Succ V)))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;t;w;s])) :
  branch read_atomic G V R m T (Succ V) (query ReadN [k;t;e;v]) B.
Proof.
  pose proof (push 4 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 4 V G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;e;v] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C read_atomic R m T (Succ V) (slot ReadN)
      [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;e;v] 1 eq_refl (here _ _)) as HI;
    pose proof (recursive_premise C read_atomic R m T (Succ V) (query ReadN [k;t;e;v])
      0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  eapply atomic_no_weak;[apply under;exact Hmodel| |apply under;exact Hfact].
  eapply transport;[|exact HS].
  split;[exact Hscope|split;[exact HI|]].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition lambda_impossible G V R m T k t w s e v B (HM:derives G (model V R m T (Succ V)))
  (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) WeakTarget [k;t;w;s])) :
  branch read_lambda G V R m T (Succ V) (query ReadN [k;t;e;v]) B.
Proof.
  pose proof (push 7 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 7 V G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C read_lambda R m T (Succ V) (slot ReadN)
      [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)]
      [k;t;e;v] 1 eq_refl (here _ _)) as HI
  end.
  eapply weak_no_lambda;[apply under;exact Hmodel|].
  eapply transport;[|apply under;exact Hfact].
  split;[apply eq_reflexivity|split;[apply symmetry;exact HI|]].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticReadbackExpansionClashes.
Print Assumptions ArithmeticReadbackExpansionClashes.atomic_impossible.
Print Assumptions ArithmeticReadbackExpansionClashes.lambda_impossible.
