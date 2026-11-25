(** Sort and variable replacement are determined by literal constructor inversion and the already proved natural and environment functionality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementInversion ArithmeticRawEnvironmentLaws ArithmeticNaturalFunctionality ArithmeticTreeDeductions ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticRawReplacementFunctionLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram ArithmeticRawReplacementInversion.ArithmeticRawReplacementInversion ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition sort_value G W R d T n E a v (HM:derives G (model W R d T (Succ W)))
 (HF:derives G (fact T (Succ W) Replace [n;E;unary TSort a;v])) : derives G (Eq (unary TSort a) v).
Proof.
 eapply run;[|exact (replace_invert G TSort _ _ _ _ _ n E a v HM HF)];split;[|exact tt].
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C sort_rule R d T (Succ W) (slot Replace)
 [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;unary TSort a;v] 2 eq_refl (here _ _)) as HE;
 pose proof (argument C sort_rule R d T (Succ W) (slot Replace)
 [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;unary TSort a;v] 3 eq_refl (here _ _)) as HV end.
 exact (transitivity _ _ _ _ (symmetry _ _ _ HE) HV).
Defined.
Definition variable_value G B W R T n E a i u v
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HN:derives G (ArithmeticCheckerFacts.fact R (Succ B) Natural [a;i]))
 (HG:derives G (fact T (Succ W) Get [E;i;u]))
 (HF:derives G (fact T (Succ W) Replace [n;E;unary TVar a;v])) : derives G (Eq u v).
Proof.
 pose proof (push 5 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 5 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 5 W G _ HN) as PN;unfold raise in PN;rewrite ArithmeticCheckerFacts.fact_rename in PN;cbn [map] in PN.
 pose proof (push 5 W G _ HG) as PG;unfold raise in PG;rewrite fact_rename in PG;cbn [map] in PG.
 eapply run;[|exact (replace_invert G TVar _ _ _ _ _ n E a v HM HF)];split;[|exact tt].
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C variable_rule R (Succ B) T (Succ W) (slot Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar a;v] 1 eq_refl (here _ _)) as HE;
 pose proof (argument C variable_rule R (Succ B) T (Succ W) (slot Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar a;v] 2 eq_refl (here _ _)) as HA;
 pose proof (argument C variable_rule R (Succ B) T (Succ W) (slot Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar a;v] 3 eq_refl (here _ _)) as HV;
 pose proof (recursive_premise C variable_rule R (Succ B) T (Succ W) (query Replace [n;E;unary TVar a;v])
 0 (slot Get) [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
 pose proof (external_premise C variable_rule R (Succ B) T (Succ W) (query Replace [n;E;unary TVar a;v])
 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HY end.
 cbn [nth] in HA;unfold up in HA;rewrite unary_rename in HA.
 pose proof (unary_injective _ TVar _ _ HA) as EA.
 match goal with |-derives ?C _=>
 assert (NI:derives C (ArithmeticCheckerFacts.fact (up 5 R) (Succ (up 5 B)) Natural [up 5 a;Var 3])) by
 (eapply ArithmeticFactTransport.transport;[|exact HY];split;[exact EA|split;[apply eq_reflexivity|exact tt]]);
 pose proof (ArithmeticNaturalFunctionality.natural_unique C _ _ (up 5 a) (up 5 i) (Var 3)
 (under _ _ _ PR) (under _ _ _ PN) NI) as EI;
 assert (GI:derives C (fact (up 5 T) (Succ (up 5 W)) Get [up 5 E;up 5 i;Var 4])) by
 (eapply ArithmeticFactTransport.transport;[|exact HX];split;[exact HE|split;[apply symmetry;exact EI|split;[apply eq_reflexivity|exact tt]]]);
 pose proof (ArithmeticRawEnvironmentLaws.get_unique C _ _ _ _ (up 5 E) (up 5 i) (up 5 u) (Var 4)
 (under _ _ _ PM) (under _ _ _ PG) GI) as EU end.
 exact (transitivity _ _ _ _ EU HV).
Defined.

End ArithmeticRawReplacementFunctionLeaves.
