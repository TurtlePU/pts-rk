(** Syntactic non-lambda propagates backward through an actual Head path. A nontrivial prefix has an application source by the original WeakTarget clauses; no source-scope oracle or normality premise is needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalStepProgram ArithmeticNormalStepConstructors ArithmeticHeadPathProgram ArithmeticHeadPathZero ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalWeakSteps ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax.
Module ArithmeticHeadNonLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.

Definition weak_branch G contract B R m N W Q n t d u
 (MS:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HB:derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.NonLambda [t]) W)) :
 branch (ArithmeticNormalWeakSteps.clause contract) G B R m N (Succ B)
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])
 (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof.
 set (j:=ArithmeticNormalWeakSteps.locals contract).
 pose proof (push j B G _ MS) as PM;unfold raise in PM;rewrite ArithmeticNormalStepProgram.model_rename in PM.
 pose proof (push j B G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticNormalStepProgram.query_rename in PB;cbn [map] in PB.
 unfold branch;rewrite ArithmeticNormalWeakSteps.local_size;fold j;unfold raise;rewrite ArithmeticNormalStepProgram.fact_rename;cbn [map].
 match goal with |-derives ?C _=>pose proof (argument C (ArithmeticNormalWeakSteps.clause contract) R m N (Succ B)
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) (ArithmeticNormalWeakSteps.arguments contract) [n;t;d;u] 1 (ArithmeticNormalWeakSteps.head_exact contract) (here _ _)) as HT end.
 cbn [ArithmeticNormalWeakSteps.arguments nth] in HT;rewrite ArithmeticNormalWeakSteps.local_size in HT;fold j in HT.
 eapply ArithmeticFactTransport.transport with (xs:=[binary TApp (ArithmeticNormalWeakSteps.function contract) (ArithmeticNormalWeakSteps.operand contract)]);[split;[exact HT|exact tt]|].
 eapply (ArithmeticNormalStepConstructors.node _ true);[apply under;exact PM|].
 eapply left_equality;[|apply under;exact PB].
 apply symmetry,ArithmeticFactTransport.call_equal;split;[exact HT|exact tt].
Defined.
Definition weak_source G B R m N W Q n t d u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MS:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HF:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]))
 (HB:derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.NonLambda [t]) W)) :
 derives G (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof. eapply ArithmeticNormalizedFacts.cases;[|exact MN|exact HF].
 split;[exact (weak_branch G true B R m N W Q n t d u MS HB)|split;[exact (weak_branch G false B R m N W Q n t d u MS HB)|exact tt]]. Defined.
Definition identity_branch G B N V H W Q n t j u
 (HU:derives G (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.NonLambda [u])) :
 branch ArithmeticHeadPathProgram.identity_rule G V N (Succ B) H (Succ V) (ArithmeticHeadPathProgram.query n t j u)
 (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof.
 pose proof (push 2 V G _ HU) as PU;unfold raise in PU;rewrite ArithmeticNormalStepProgram.fact_rename in PU;cbn [map] in PU.
 pose proof (ArithmeticHeadPathZero.identity_branch G V N (Succ B) H n t j u) as HE.
 unfold branch,raise in HE;cbn [rename_formula] in HE.
 unfold branch,raise;rewrite ArithmeticNormalStepProgram.fact_rename;cbn [map].
 eapply ArithmeticFactTransport.transport;[|apply under;exact PU].
 split;[apply symmetry;eapply and_right;exact HE|exact tt].
Defined.
Definition step_branch G B R m N V H W Q n t j u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MS:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HB:derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.NonLambda [t]) W)) :
 branch ArithmeticHeadPathProgram.step_rule G V N (Succ B) H (Succ V) (ArithmeticHeadPathProgram.query n t j u)
 (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof.
 pose proof (push 6 V G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 6 V G _ MS) as PS;unfold raise in PS;rewrite ArithmeticNormalStepProgram.model_rename in PS.
 pose proof (push 6 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticNormalStepProgram.query_rename in PB;cbn [map] in PB.
 unfold branch,raise;rewrite ArithmeticNormalStepProgram.fact_rename;cbn [map].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule N (Succ B) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule N (Succ B) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 1 eq_refl (here _ _)) as HT;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule N (Succ B) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 eapply weak_source;[apply under;exact PN|apply under;exact PS| |apply under;exact PB].
 eapply ArithmeticFactTransport.transport;[|exact HW].
 split;[exact HN|split;[exact HT|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition transport G B R m N V H W Q n t j u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MH:derives G (ArithmeticHeadPathProgram.model V N (Succ B) H))
 (MS:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HU:derives G (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.NonLambda [u]))
 (HB:derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.NonLambda [t]) W)) :
 derives G (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof. eapply ArithmeticHeadPathProgram.cases;[|exact MH|exact HF].
 split;[exact (identity_branch G B N V H W Q n t j u HU)|split;[exact (step_branch G B R m N V H W Q n t j u MN MS HB)|exact tt]]. Defined.

End ArithmeticHeadNonLambda.
