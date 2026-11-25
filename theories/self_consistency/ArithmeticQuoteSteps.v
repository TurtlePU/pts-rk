(** Normal and atomic-normal inversion discharges every quotation step.
    The wrapper calls the proved atomic step, never a same-code induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
  ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases
  ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax ArithmeticQuoteTotalitySyntax ArithmeticQuoteConstructors ArithmeticQuoteClauseSteps.
Module ArithmeticQuoteSteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
  ArithmeticQuoteEnvelopes.ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax.ArithmeticQuoteOutputSyntax
  ArithmeticQuoteTotalitySyntax.ArithmeticQuoteTotalitySyntax ArithmeticQuoteClauseSteps.ArithmeticQuoteClauseSteps.
Definition atomic_step G V R m T Z U n t (MS:derives G (model V R m T (Succ V)))
  (MT:derives G (model Z R m U (Succ Z))) (HC:derives G (Le (limit V) Z))
  (HP:derives G (before (property V T Z U) t)) (HF:derives G (fact T (Succ V) AtomicNormal [n;t])) :
  derives G (certificate false Z U n t).
Proof.
  eapply cases;[|exact MS|exact HF].
  split;[exact (leaf_step G false V R m T Z U n t MT HC HF)|].
  split;[exact (leaf_step G true V R m T Z U n t MT HC HF)|].
  split;[exact (node_step G PiNode V R m T Z U n t MT HC HP HF)|].
  split;[exact (node_step G AppNode V R m T Z U n t MT HC HP HF)|exact tt].
Defined.
Definition atomic_branch G V R m T Z U n t (MS:derives G (model V R m T (Succ V)))
  (MT:derives G (model Z R m U (Succ Z))) (HC:derives G (Le (limit V) Z))
  (HP:derives G (before (property V T Z U) t)) (HF:derives G (fact T (Succ V) Normal [n;t])) :
  branch normal_atomic G V R m T (Succ V) (query Normal [n;t]) (certificate true Z U n t).
Proof.
  pose proof (push 2 V G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
  pose proof (push 2 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 2 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 2 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 2 V G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
  unfold branch,raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C normal_atomic R m T (Succ V) (slot Normal) [Var 0;Var 1]
      [n;t] 0 eq_refl (here _ _)) as HL;
    pose proof (argument C normal_atomic R m T (Succ V) (slot Normal) [Var 0;Var 1]
      [n;t] 1 eq_refl (here _ _)) as HI;
    pose proof (recursive_premise C normal_atomic R m T (Succ V) (query Normal [n;t])
      0 (slot AtomicNormal) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HA
  end.
  eapply ArithmeticQuoteConstructors.atomic;[apply under;exact PT|apply under;exact PC|apply under;exact PF|].
  eapply atomic_step;[apply under;exact PS|apply under;exact PT|apply under;exact PC|apply under;exact PP|].
  eapply transport;[|exact HA].
  split;[exact HL|split;[exact HI|exact tt]].
Defined.
Definition normal_step G V R m T Z U n t (MS:derives G (model V R m T (Succ V)))
  (MT:derives G (model Z R m U (Succ Z))) (HC:derives G (Le (limit V) Z))
  (HP:derives G (before (property V T Z U) t)) (HF:derives G (fact T (Succ V) Normal [n;t])) :
  derives G (certificate true Z U n t).
Proof.
  eapply cases;[|exact MS|exact HF].
  split;[exact (atomic_branch G V R m T Z U n t MS MT HC HP HF)|].
  split;[exact (node_step G LamNode V R m T Z U n t MT HC HP HF)|exact tt].
Defined.
End ArithmeticQuoteSteps.
Print Assumptions ArithmeticQuoteSteps.atomic_step.
Print Assumptions ArithmeticQuoteSteps.normal_step.
