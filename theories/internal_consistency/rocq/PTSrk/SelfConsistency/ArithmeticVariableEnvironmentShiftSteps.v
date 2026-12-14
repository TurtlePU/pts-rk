(** Literal empty/extension cases of consecutive-variable shift preservation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticNormalCallBounds
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentConstructors ArithmeticVariableEnvironmentBounds ArithmeticVariableEnvironmentShiftSyntax ArithmeticVariableEnvironmentShiftNode.
Module ArithmeticVariableEnvironmentShiftSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticVariableEnvironmentBounds.ArithmeticVariableEnvironmentBounds ArithmeticVariableEnvironmentShiftSyntax.ArithmeticVariableEnvironmentShiftSyntax.
Definition empty_step G B W L R A T i E F
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (HC:derives G (cover B W L)) (BI:derives G (Le i (Succ B))) (BF:derives G (Le F W)) :
  branch shift_empty G W R (Succ B) T (Succ W) (query EnvShift [E;F]) (fact A (Succ L) Context [Succ i;F]).
Proof.
  unfold branch;rewrite raise_zero.
  match goal with |-derives ?C _=>
    pose proof (argument C shift_empty R (Succ B) T (Succ W) (slot EnvShift)
      [atom GEmpty;atom GEmpty] [E;F] 1 eq_refl (here _ _)) as HF end.
  cbn [nth local_count] in HF;unfold up in HF;rewrite term_identity in HF.
  match goal with |-derives ?C _=>assert (HN:derives C (ArithmeticVariableEnvironmentProgram.fact A (Succ L) (Succ i) (atom GEmpty))) end.
  { eapply ArithmeticVariableEnvironmentConstructors.empty;[apply under;exact MA|].
    eapply head_bound;[apply under;exact HC|apply ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.successor_monotone;apply under;exact BI|].
    eapply left_equality;[apply symmetry;exact HF|apply under;exact BF]. }
  eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[exact HF|exact tt]].
Defined.
Definition node_step G B W L R A T i E F
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (HC:derives G (cover B W L)) (BF:derives G (Le F W))
  (HP:derives G (before (property B W L A T) E)) (HN:derives G (fact A (Succ L) Context [i;E])) :
  branch shift_extension G W R (Succ B) T (Succ W) (query EnvShift [E;F]) (fact A (Succ L) Context [Succ i;F]).
Proof.
  pose proof (push 4 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 4 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (push 4 W G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
  pose proof (push 4 W G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
  pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 4 W G _ HN) as PH;unfold raise in PH;rewrite fact_rename in PH;cbn [map] in PH.
  unfold branch,raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C shift_extension R (Succ B) T (Succ W) (slot EnvShift)
      [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 0 eq_refl (here _ _)) as HE;
    pose proof (argument C shift_extension R (Succ B) T (Succ W) (slot EnvShift)
      [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 1 eq_refl (here _ _)) as HF;
    pose proof (recursive_premise C shift_extension R (Succ B) T (Succ W) (query EnvShift [E;F])
      0 (slot EnvShift) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
    pose proof (external_premise C shift_extension R (Succ B) T (Succ W) (query EnvShift [E;F])
      0 Shift [Zero;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
    assert (HI:derives C (ArithmeticVariableEnvironmentProgram.fact (up 4 A) (Succ (up 4 L)) (up 4 i)
      (binary GExtend (Var 0) (Var 1)))) by
      (eapply transport;[|apply under;exact PH];split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]]);
    assert (HFN:derives C (ArithmeticVariableEnvironmentProgram.fact (up 4 A) (Succ (up 4 L))
      (Succ (up 4 i)) (binary GExtend (Var 2) (Var 3)))) end.
  { eapply ArithmeticVariableEnvironmentShiftNode.node_result;[apply under;exact PR|apply under;exact PA|apply under;exact PC| | |exact HI|exact HX|exact HS].
    - eapply left_equality;[apply symmetry;exact HF|apply under;exact PF].
    - eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]]. }
  eapply transport;[|exact HFN];split;[apply eq_reflexivity|split;[exact HF|exact tt]].
Defined.
End ArithmeticVariableEnvironmentShiftSteps.
Print Assumptions ArithmeticVariableEnvironmentShiftSteps.node_step.
