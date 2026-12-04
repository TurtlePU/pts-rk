(** The literal EnvScope clauses close constructive consecutive-variable shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticVariableEnvironmentProgram ArithmeticVariableListBounds ArithmeticVariableShiftSyntax ArithmeticVariableShiftConstruction ArithmeticVariableShiftNode.
Module ArithmeticVariableShiftSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticVariableListBounds.ArithmeticVariableListBounds ArithmeticVariableShiftSyntax.ArithmeticVariableShiftSyntax.
Definition empty_step G N W R T A i k E
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HI:derives G (Le (Add (Succ i) k) N)) :
  branch scope_empty G W R (Succ W) T (Succ W) (query EnvScope [N;k;E]) (certificate N W T A i k E).
Proof.
  pose proof (push 1 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 1 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (push 1 W G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 1 W G _ HI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
  unfold branch,raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C scope_empty R (Succ W) T (Succ W) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [N;k;E] 1 eq_refl (here _ _)) as HK;
    pose proof (argument C scope_empty R (Succ W) T (Succ W) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [N;k;E] 2 eq_refl (here _ _)) as HE end.
  eapply length_equal;[exact HK|];eapply source_equal;[exact HE|].
  eapply ArithmeticVariableShiftConstruction.empty;[relax PT|relax PA|relax PC|].
  eapply transitive;[apply extend_right|relax PI].
Defined.
Definition node_step G N W R T A i k E
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HI:derives G (Le (Add (Succ i) k) N))
  (HP:derives G (before (property N W T A) k))
  (HV:derives G (ArithmeticVariableEnvironmentProgram.fact A (Succ W) i E)) :
  branch scope_extension G W R (Succ W) T (Succ W) (query EnvScope [N;k;E]) (certificate N W T A i k E).
Proof.
  pose proof (push 4 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 4 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 4 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (push 4 W G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 4 W G _ HI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
  pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 4 W G _ HV) as PV;unfold raise in PV;rewrite ArithmeticVariableEnvironmentProgram.fact_rename in PV.
  unfold branch,raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C scope_extension R (Succ W) T (Succ W) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [N;k;E] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C scope_extension R (Succ W) T (Succ W) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [N;k;E] 1 eq_refl (here _ _)) as HK;
    pose proof (argument C scope_extension R (Succ W) T (Succ W) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [N;k;E] 2 eq_refl (here _ _)) as HE;
    pose proof (recursive_premise C scope_extension R (Succ W) T (Succ W) (query EnvScope [N;k;E])
      0 (slot EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS end.
  eapply length_equal;[exact HK|];eapply source_equal;[exact HE|].
  eapply ArithmeticVariableShiftNode.node_result;[relax PR|relax PT|relax PA|relax PC| | | |].
  - eapply left_equality;[apply addition_right,symmetry;exact HK|relax PI].
  - eapply prior_value;[relax PP|eapply right_equality;[exact HK|apply reflexive]].
  - eapply transport;[|relax PV];split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]].
  - eapply transport;[|exact HS];split;[exact HN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticVariableShiftSteps.
Print Assumptions ArithmeticVariableShiftSteps.empty_step.
Print Assumptions ArithmeticVariableShiftSteps.node_step.
