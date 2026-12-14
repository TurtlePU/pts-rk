(** A normal input admitting atomic readback is atomic-normal. The lambda
    alternative is rejected by the literal atomic-readback constructor view. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion ArithmeticNormalAtomicView.
Module ArithmeticNormalReadAtomicInput.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.
Definition lambda_impossible G V R m T h n t d u (HM:derives G (model V R m T h))
  (HF:derives G (fact T h ReadA [n;t;d;u])) :
  branch normal_lambda G V R m T h (query Normal [n;t]) (fact T h AtomicNormal [n;t]).
Proof.
  pose proof (push 3 V G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 V G _ HF) as Hread;unfold raise in Hread;rewrite fact_rename in Hread;cbn [map] in Hread.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>pose proof (argument C normal_lambda R m T h (slot Normal)
    [Var 0;binary TLam (Var 1) (Var 2)] [n;t] 1 eq_refl (here _ _)) as HI end.
  eapply ArithmeticNormalizedInversion.atomic_no_lambda;[apply under;exact Hmodel|].
  eapply transport;[|apply under;exact Hread].
  split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition atomic_input G V R m T h n t d u (HM:derives G (model V R m T h))
  (HN:derives G (fact T h Normal [n;t])) (HF:derives G (fact T h ReadA [n;t;d;u])) :
  derives G (fact T h AtomicNormal [n;t]).
Proof.
  eapply cases;[|exact HM|exact HN].
  split;[apply ArithmeticNormalAtomicView.atomic_branch|].
  split;[exact (lambda_impossible G V R m T h n t d u HM HF)|exact tt].
Defined.
End ArithmeticNormalReadAtomicInput.
Print Assumptions ArithmeticNormalReadAtomicInput.atomic_input.
