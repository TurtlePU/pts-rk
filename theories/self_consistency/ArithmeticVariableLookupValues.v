(** Complete bounded induction: every accepted environment lookup preserves
    the actual external fact stored by the finite entry invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticEnvironmentLookupFunctionality ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentViews ArithmeticVariableLookupSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalInjectivity ArithmeticCallCongruence ArithmeticAdditionOrder ArithmeticSuccessorDeductions.

Module ArithmeticVariableLookupValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentLookupFunctionality.ArithmeticEnvironmentLookupFunctionality
  ArithmeticVariableLookupSyntax.ArithmeticVariableLookupSyntax.
Import ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition zero_value G B L R A E i a u
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (HS:derives G (fact A (Succ L) Context [i;binary GExtend E u]))
  (HN:derives G (fact R (Succ B) Natural [a;Add i Zero])) : derives G (Eq u (unary TVar a)).
Proof.
  assert (NN:derives G (fact R (Succ B) Natural [a;i])).
  { eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[apply arithmetic,addition_zero|exact tt]]. }
  pose proof (push 1 L G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 1 L G _ NN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map] in PN.
  pose proof (ArithmeticVariableEnvironmentViews.extension_view G L R (Succ B) A (Succ L) i E u MA HS) as HV.
  unfold ArithmeticVariableEnvironmentViews.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula];rewrite ArithmeticArgumentPruning.ArithmeticArgumentPruning.unary_rename.
  eapply transitivity;[eapply and_left;apply here|].
  unfold unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
  eapply ArithmeticNaturalInjectivity.natural_injective;[apply under;exact PR|eapply and_right;eapply and_right;apply here|apply under;exact PN].
Defined.
Definition successor_value G B W L R A T E i j a u v
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (IH:derives G (at_code B W L R A T E))
  (HS:derives G (fact A (Succ L) Context [i;binary GExtend E u]))
  (HL:derives G (fact T (Succ W) Positive [E;j;v]))
  (HN:derives G (fact R (Succ B) Natural [a;Add i (Succ j)])) : derives G (Eq v (unary TVar a)).
Proof.
  assert (NN:derives G (fact R (Succ B) Natural [a;Add (Succ i) j])).
  { eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[|exact tt]].
    eapply transitivity;[apply arithmetic,addition_successor|apply symmetry,left_successor]. }
  pose proof (push 1 L G _ IH) as PI;unfold raise in PI;rewrite at_rename in PI.
  pose proof (push 1 L G _ HL) as PL;unfold raise in PL;rewrite fact_rename in PL;cbn [map] in PL.
  pose proof (push 1 L G _ NN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN.
  pose proof (ArithmeticVariableEnvironmentViews.extension_view G L R (Succ B) A (Succ L) i E u MA HS) as HV.
  unfold ArithmeticVariableEnvironmentViews.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;cbn [rename_formula];rewrite ArithmeticArgumentPruning.ArithmeticArgumentPruning.unary_rename.
  eapply use_at;[apply under;exact PI|eapply and_left;eapply and_right;apply here|apply under;exact PL|apply under;exact PN].
Defined.
End ArithmeticVariableLookupValues.
Print Assumptions ArithmeticVariableLookupValues.zero_value.
Print Assumptions ArithmeticVariableLookupValues.successor_value.
