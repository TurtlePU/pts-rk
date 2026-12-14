(** The consecutive-variable shift step reuses the parent source-list induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWitnessAssignments
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticVariableEnvironmentProgram.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax ArithmeticIndexBump ArithmeticVariableEnvironmentConstructors ArithmeticVariableEnvironmentBounds.

From PTSrk.SelfConsistency Require Import ArithmeticVariableEnvironmentViews ArithmeticVariableEnvironmentShiftEntry ArithmeticVariableEnvironmentShiftSyntax.

Module ArithmeticVariableEnvironmentShiftNode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticVariableEnvironmentProgram.ArithmeticVariableEnvironmentProgram.
Import ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticVariableEnvironmentBounds.ArithmeticVariableEnvironmentBounds.
Import ArithmeticVariableEnvironmentShiftSyntax.ArithmeticVariableEnvironmentShiftSyntax.
Definition node_result G B W L R A T i E u F v
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MA:derives G (model L R (Succ B) A (Succ L)))
  (HC:derives G (cover B W L)) (HF:derives G (Le (binary GExtend F v) W))
  (IH:derives G (at_code B W L A T E))
  (HN:derives G (fact A (Succ L) i (binary GExtend E u)))
  (HS:derives G (ArithmeticCheckerFacts.fact T (Succ W) Natural [E;F]))
  (HU:derives G (ArithmeticCheckerFacts.fact R (Succ B) Shift [Zero;u;v])) :
  derives G (fact A (Succ L) (Succ i) (binary GExtend F v)).
Proof.
  pose proof (push 1 L G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 1 L G _ MA) as PA;unfold raise in PA;rewrite model_rename in PA.
  pose proof (push 1 L G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
  pose proof (push 1 L G _ HF) as PF;unfold raise in PF;cbn [rename_formula] in PF;rewrite binary_rename in PF.
  pose proof (push 1 L G _ IH) as PI;unfold raise in PI;rewrite at_rename in PI.
  pose proof (push 1 L G _ HS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.fact_rename in PS;cbn [map] in PS.
  pose proof (push 1 L G _ HU) as PU;unfold raise in PU;rewrite ArithmeticCheckerFacts.fact_rename in PU;cbn [map rename_term] in PU.
  pose proof (ArithmeticVariableEnvironmentViews.extension_view G L R (Succ B) A (Succ L) i E u MA HN) as HV.
  unfold ArithmeticVariableEnvironmentViews.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite fact_rename,binary_rename;cbn [rename_term].
  match goal with |-derives ?C _=>
    assert (NN:derives C (ArithmeticCheckerFacts.fact (up 1 R) (Succ (up 1 B)) Natural [Var 0;up 1 i])) by
      (eapply and_right;eapply and_right;apply here);
    assert (EN:derives C (Le (up 1 i) (up 1 B))) by
      (apply reflects;exact (ArithmeticCheckerFacts.field_bound C _ _ Natural [Var 0;up 1 i] 1 NN)) end.
  eapply ArithmeticVariableEnvironmentShiftEntry.entry_shift;[apply under;exact PR|apply under;exact PA|apply under;exact PC|apply under;exact PF| |exact NN|].
  - eapply use_at;[apply under;exact PI|apply successor_monotone;exact EN|eapply and_left;eapply and_right;apply here|apply under;exact PS].
  - eapply transport;[|apply under;exact PU];split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticVariableEnvironmentShiftNode.
Print Assumptions ArithmeticVariableEnvironmentShiftNode.node_result.
