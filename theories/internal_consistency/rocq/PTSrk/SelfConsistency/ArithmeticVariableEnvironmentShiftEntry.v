(** Variable shifting increments the actual decoded list offset. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWitnessAssignments
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticVariableEnvironmentProgram.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax ArithmeticIndexBump ArithmeticVariableEnvironmentConstructors ArithmeticVariableEnvironmentBounds.

Module ArithmeticVariableEnvironmentShiftEntry.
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
Definition extension_equal G L R d A i F v a
  (HM:derives G (model L R d A (Succ L))) (HE:derives G (Eq v (unary TVar a)))
  (HP:derives G (fact A (Succ L) (Succ i) F))
  (HN:derives G (ArithmeticCheckerFacts.fact R d Natural [a;i]))
  (HB:derives G (Le (query i (binary GExtend F v)) L)) : derives G (fact A (Succ L) i (binary GExtend F v)).
Proof.
  assert (EF:derives G (Eq (binary GExtend F (unary TVar a)) (binary GExtend F v))) by
    (apply binary_equal;[apply eq_reflexivity|apply symmetry;exact HE]).
  assert (HV:derives G (fact A (Succ L) i (binary GExtend F (unary TVar a)))).
  { eapply ArithmeticVariableEnvironmentConstructors.extension;[exact HM|exact HP|exact HN|].
    eapply left_equality;[|exact HB].
    unfold query;apply ArithmeticFactTransport.call_equal;split;[apply eq_reflexivity|split;[apply symmetry;exact EF|exact tt]]. }
  unfold fact in *;eapply transport;[|exact HV];split;[apply eq_reflexivity|split;[exact EF|exact tt]].
Defined.
Definition entry_shift G B W L R A i F a v
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MA:derives G (model L R (Succ B) A (Succ L)))
  (HC:derives G (cover B W L)) (HF:derives G (Le (binary GExtend F v) W))
  (HP:derives G (fact A (Succ L) (Succ (Succ i)) F))
  (HN:derives G (ArithmeticCheckerFacts.fact R (Succ B) Natural [a;i]))
  (HS:derives G (ArithmeticCheckerFacts.fact R (Succ B) Shift [Zero;unary TVar a;v])) :
  derives G (fact A (Succ L) (Succ i) (binary GExtend F v)).
Proof.
  assert (HI:derives G (Le i B)) by
    (apply reflects;exact (ArithmeticCheckerFacts.field_bound G R (Succ B) Natural [a;i] 1 HN)).
  pose proof (push 2 B G _ MA) as PA;unfold raise in PA;rewrite model_rename in PA.
  pose proof (push 2 B G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
  pose proof (push 2 B G _ HF) as PF;unfold raise in PF;cbn [rename_formula] in PF;rewrite binary_rename in PF.
  pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite fact_rename in PP;cbn [rename_term] in PP.
  pose proof (push 2 B G _ HI) as PI;unfold raise in PI;cbn [rename_formula] in PI.
  pose proof (ArithmeticShiftIndexView.variable_view G B R Zero a i v MR HN HS) as HV.
  unfold ArithmeticShiftIndexViewSyntax.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite fact_rename,binary_rename;cbn [rename_term].
  match goal with |-derives ?C _=>
    assert (EN:derives C (Eq (Var 0) (Succ (up 2 i)))) by
      (eapply ArithmeticIndexBump.above_value;[apply zero|eapply and_right;eapply and_right;apply here]);
    assert (NN:derives C (ArithmeticCheckerFacts.fact (up 2 R) (Succ (up 2 B)) Natural [Var 1;Succ (up 2 i)])) by
      (eapply transport;[|eapply and_left;eapply and_right;apply here];split;[apply eq_reflexivity|split;[exact EN|exact tt]]) end.
  eapply extension_equal;[apply under;exact PA|eapply and_left;apply here|apply under;exact PP|exact NN|].
  eapply head_bound;[apply under;exact PC|apply successor_monotone,successor_right;apply under;exact PI|apply under;exact PF].
Defined.
End ArithmeticVariableEnvironmentShiftEntry.
Print Assumptions ArithmeticVariableEnvironmentShiftEntry.entry_shift.
