(** Literal normal-form clauses construct bounded identity readback. Only
    strict binary children invoke the joint source-code induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHornProofs
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases
  ArithmeticNormalConstructors ArithmeticNormalViews ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax ArithmeticQuoteTotalitySyntax
  ArithmeticQuoteConstructors ArithmeticQuoteNodes.
Module ArithmeticQuoteClauseSteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
  ArithmeticNormalConstructors.ArithmeticNormalConstructors ArithmeticNormalViews.ArithmeticNormalViews
  ArithmeticQuoteEnvelopes.ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax.ArithmeticQuoteOutputSyntax
  ArithmeticQuoteTotalitySyntax.ArithmeticQuoteTotalitySyntax.
Definition leaf_step G variable V R m T Z U n t (HM:derives G (model Z R m U (Succ Z)))
  (HC:derives G (Le (limit V) Z)) (HF:derives G (fact T (Succ V) AtomicNormal [n;t])) :
  branch (leaf_clause variable) G V R m T (Succ V) (query AtomicNormal [n;t]) (certificate false Z U n t).
Proof.
  pose proof (push 2 V G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 2 V G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
  unfold branch;rewrite leaf_size;unfold raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (leaf_clause variable) R m T (Succ V) (slot AtomicNormal)
      [Var 0;unary (leaf_tag variable) (Var 1)] [n;t] 0 ltac:(destruct variable;reflexivity) (here _ _)) as HL;
    pose proof (argument C (leaf_clause variable) R m T (Succ V) (slot AtomicNormal)
      [Var 0;unary (leaf_tag variable) (Var 1)] [n;t] 1 ltac:(destruct variable;reflexivity) (here _ _)) as HI;
    pose proof (external_premise C (leaf_clause variable) R m T (Succ V) (query AtomicNormal [n;t])
      0 Scope [Var 0;unary (leaf_tag variable) (Var 1)] ltac:(destruct variable;cbn;lia)
      ltac:(destruct variable;reflexivity) (here _ _)) as HS
  end.
  cbn [nth] in HL,HI;rewrite leaf_size in HL,HI,HS.
  eapply input_equal;[exact HI|].
  eapply ArithmeticQuoteConstructors.leaf;[apply under;exact PM|apply under;exact PC| |].
  - eapply transport;[|apply under;exact PF].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]].
  - eapply transport;[|exact HS].
    split;[exact HL|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition node_step G q V R m T Z U n t (HM:derives G (model Z R m U (Succ Z)))
  (HC:derives G (Le (limit V) Z)) (HP:derives G (before (property V T Z U) t))
  (HF:derives G (fact T (Succ V) (normal_op (normal q)) [n;t])) :
  branch (node_clause q) G V R m T (Succ V) (query (normal_op (normal q)) [n;t]) (certificate (normal q) Z U n t).
Proof.
  pose proof (push 3 V G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 3 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 3 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 3 V G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
  unfold branch;rewrite node_size;unfold raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (node_clause q) R m T (Succ V) (slot (normal_op (normal q)))
      [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 0 ltac:(destruct q;reflexivity) (here _ _)) as HL;
    pose proof (argument C (node_clause q) R m T (Succ V) (slot (normal_op (normal q)))
      [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 1 ltac:(destruct q;reflexivity) (here _ _)) as HI;
    pose proof (recursive_premise C (node_clause q) R m T (Succ V) (query (normal_op (normal q)) [n;t])
      0 (slot (normal_op (first_normal q))) [Var 0;Var 1] ltac:(destruct q;cbn;lia)
      ltac:(destruct q;reflexivity) (here _ _)) as HA;
    pose proof (recursive_premise C (node_clause q) R m T (Succ V) (query (normal_op (normal q)) [n;t])
      1 (slot Normal) [next q (Var 0);Var 2] ltac:(destruct q;cbn;lia)
      ltac:(destruct q;reflexivity) (here _ _)) as HB
  end.
  cbn [nth] in HL,HI;rewrite node_size in HL,HI,HA,HB.
  eapply input_equal;[exact HI|].
  eapply ArithmeticQuoteNodes.node_total;[apply under;exact PM|apply under;exact PC| | |].
  - eapply transport;[|apply under;exact PF].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]].
  - eapply (use_at _ (first_normal q));[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HI|apply first_bound]]|].
    eapply transport;[|exact HA].
    split;[exact HL|split;[apply eq_reflexivity|exact tt]].
  - eapply (use_at _ true);[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HI|apply second_bound]]|].
    eapply transport;[|exact HB].
    split;[apply next_equal;exact HL|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticQuoteClauseSteps.
Print Assumptions ArithmeticQuoteClauseSteps.leaf_step.
Print Assumptions ArithmeticQuoteClauseSteps.node_step.
