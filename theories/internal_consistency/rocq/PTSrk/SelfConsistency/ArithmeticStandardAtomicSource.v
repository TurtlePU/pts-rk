(** A Standard path to an existing atomic normal form has a syntactically non-lambda source in the constructed step model. The proof uses literal head and Standard cases, including lambda exclusion; every guard-query bound is derived. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalStepProgram ArithmeticNormalStepConstructors ArithmeticHeadNonLambda ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardProgressBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalInversion ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax ArithmeticHornProofs ArithmeticScopeConstructors.
Module ArithmeticStandardAtomicSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticHornProofs.ArithmeticHornProofs ArithmeticScopeConstructors.ArithmeticScopeConstructors.

Definition head_field G B H n t j u z (HF:derives G (ArithmeticHeadPathProgram.fact B H n t j u)) : derives G (Le (nth z [n;t;j;u] Zero) B).
Proof. apply reflects;exact (field_bound G H (Succ B) Context [n;t;j;u] z HF). Defined.
Definition from_leaf G variable B R m N H Q n t j a
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MH:derives G (ArithmeticHeadPathProgram.model B N (Succ B) H))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q))
 (HF:derives G (ArithmeticHeadPathProgram.fact B H n t j (unary (leaf_tag variable) a))) :
 derives G (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof.
 eapply ArithmeticHeadNonLambda.transport;[exact MN|exact MH|exact MQ|exact HF| |].
 - eapply ArithmeticNormalStepConstructors.leaf;[exact MQ|apply ArithmeticStandardProgressBounds.nonlambda_bound;exact (head_field G B H n t j (unary (leaf_tag variable) a) 3 HF)].
 - apply ArithmeticStandardProgressBounds.nonlambda_bound;exact (head_field G B H n t j (unary (leaf_tag variable) a) 1 HF).
Defined.
Definition from_node G application B R m N H Q n t j a b
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MH:derives G (ArithmeticHeadPathProgram.model B N (Succ B) H))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q))
 (HF:derives G (ArithmeticHeadPathProgram.fact B H n t j (binary (ArithmeticNormalStepProgram.nonlambda_tag application) a b))) :
 derives G (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof.
 eapply ArithmeticHeadNonLambda.transport;[exact MN|exact MH|exact MQ|exact HF| |].
 - eapply ArithmeticNormalStepConstructors.node;[exact MQ|apply ArithmeticStandardProgressBounds.nonlambda_bound;exact (head_field G B H n t j (binary (ArithmeticNormalStepProgram.nonlambda_tag application) a b) 3 HF)].
 - apply ArithmeticStandardProgressBounds.nonlambda_bound;exact (head_field G B H n t j (binary (ArithmeticNormalStepProgram.nonlambda_tag application) a b) 1 HF).
Defined.
Definition leaf_rule variable:=ArithmeticStandardProgram.leaf (leaf_tag variable).
Lemma leaf_size variable : local_count (body (leaf_rule variable))=4.
Proof. destruct variable;reflexivity. Qed.
Definition leaf_branch G variable B R m N H S Q n t j u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MH:derives G (ArithmeticHeadPathProgram.model B N (Succ B) H))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q)) :
 branch (leaf_rule variable) G B H (Succ B) S (Succ B) (ArithmeticStandardProgram.query n t j u)
 (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof.
 pose proof (push 4 B G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 4 B G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (push 4 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename,ArithmeticStandardProgressBounds.limit_rename in PQ.
 unfold branch;rewrite leaf_size;unfold raise;rewrite ArithmeticNormalStepProgram.fact_rename,ArithmeticStandardProgressBounds.limit_rename;cbn [map].
 match goal with |-derives ?C _=>
 pose proof (argument C (leaf_rule variable) H (Succ B) S (Succ B) Context [Var 0;Var 1;Var 2;unary (leaf_tag variable) (Var 3)] [n;t;j;u] 1 ltac:(destruct variable;reflexivity) (here _ _)) as HT;
 pose proof (external_premise C (leaf_rule variable) H (Succ B) S (Succ B) (ArithmeticStandardProgram.query n t j u) 0 Context
 [Var 0;Var 1;Var 2;unary (leaf_tag variable) (Var 3)] ltac:(destruct variable;cbn;lia) ltac:(destruct variable;reflexivity) (here _ _)) as HH
 end.
 rewrite leaf_size in HT,HH.
 eapply ArithmeticFactTransport.transport with (xs:=[Var 1]);[split;[exact HT|exact tt]|].
 eapply from_leaf;[apply under;exact PN|apply under;exact PH|apply under;exact PQ|exact HH].
Defined.
Definition node_rule q:=ArithmeticStandardProgram.binary_rule (tag q) (match q with AppNode=>false|_=>true end).
Lemma node_size q : local_count (body (node_rule q))=9.
Proof. destruct q;reflexivity. Qed.
Definition node_branch G q B R m N H S Q n t j u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MH:derives G (ArithmeticHeadPathProgram.model B N (Succ B) H))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q))
 (HU:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.AtomicNormal [n;u])) :
 branch (node_rule q) G B H (Succ B) S (Succ B) (ArithmeticStandardProgram.query n t j u)
 (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof.
 pose proof (push 9 B G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 9 B G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (push 9 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename,ArithmeticStandardProgressBounds.limit_rename in PQ.
 pose proof (push 9 B G _ HU) as PU;unfold raise in PU;rewrite ArithmeticNormalizedFacts.fact_rename in PU;cbn [map] in PU.
 unfold branch;rewrite node_size;unfold raise;rewrite ArithmeticNormalStepProgram.fact_rename,ArithmeticStandardProgressBounds.limit_rename;cbn [map].
 match goal with |-derives ?C _=>
 pose proof (argument C (node_rule q) H (Succ B) S (Succ B) Context [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 1 ltac:(destruct q;reflexivity) (here _ _)) as HT;
 pose proof (argument C (node_rule q) H (Succ B) S (Succ B) Context [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 3 ltac:(destruct q;reflexivity) (here _ _)) as HE;
 pose proof (external_premise C (node_rule q) H (Succ B) S (Succ B) (ArithmeticStandardProgram.query n t j u) 0 Context
 [Var 0;Var 1;Var 2;binary (tag q) (Var 5) (Var 6)] ltac:(destruct q;cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as HH
 end.
 rewrite node_size in HT,HE,HH;cbn [nth] in HT,HE.
 destruct q.
 - eapply ArithmeticFactTransport.transport with (xs:=[Var 1]);[split;[exact HT|exact tt]|].
   eapply (from_node _ false);[apply under;exact PN|apply under;exact PH|apply under;exact PQ|exact HH].
 - apply false_elim;eapply ArithmeticNormalInversion.atomic_no_lambda;[apply under;exact PN|].
   eapply ArithmeticFactTransport.transport;[|apply under;exact PU].
   split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]].
 - eapply ArithmeticFactTransport.transport with (xs:=[Var 1]);[split;[exact HT|exact tt]|].
   eapply (from_node _ true);[apply under;exact PN|apply under;exact PH|apply under;exact PQ|exact HH].
Defined.
Definition source G B R m N H S Q n t j u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MH:derives G (ArithmeticHeadPathProgram.model B N (Succ B) H))
 (MS:derives G (ArithmeticStandardProgram.model B H (Succ B) S))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j u))
 (HU:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.AtomicNormal [n;u])) :
 derives G (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof. eapply ArithmeticStandardProgram.cases;[|exact MS|exact HF].
 split;[exact (leaf_branch G false B R m N H S Q n t j u MN MH MQ)|].
 split;[exact (leaf_branch G true B R m N H S Q n t j u MN MH MQ)|].
 split;[exact (node_branch G PiNode B R m N H S Q n t j u MN MH MQ HU)|].
 split;[exact (node_branch G LamNode B R m N H S Q n t j u MN MH MQ HU)|].
 split;[exact (node_branch G AppNode B R m N H S Q n t j u MN MH MQ HU)|exact tt].
Defined.

End ArithmeticStandardAtomicSource.
