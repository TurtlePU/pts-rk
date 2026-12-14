(** The two actual EnvScope clauses close bounded environment shift totality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticShiftEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticEnvironmentShiftBounds ArithmeticEnvironmentShiftSyntax ArithmeticEnvironmentShiftConstruction ArithmeticEnvironmentShiftWitnesses.
Module ArithmeticEnvironmentShiftSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds ArithmeticEnvironmentShiftSyntax.ArithmeticEnvironmentShiftSyntax.
Definition empty_step G B W R V S T Z U n k E
  (MT:derives G (model Z S (Succ V) U (Succ Z)))
  (CT:derives G (Le (limit B W) Z)) (BE:derives G (Le E W)) :
  branch scope_empty G W R (Succ B) T (Succ W) (query EnvScope [n;k;E]) (certificate B W Z U n k E).
Proof.
  pose proof (push 1 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 1 W G _ CT) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 1 W G _ BE) as PE;unfold raise in PE;cbn [rename_formula] in PE.
  unfold branch,raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C scope_empty R (Succ B) T (Succ W) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [n;k;E] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C scope_empty R (Succ B) T (Succ W) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [n;k;E] 1 eq_refl (here _ _)) as HK;
    pose proof (argument C scope_empty R (Succ B) T (Succ W) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [n;k;E] 2 eq_refl (here _ _)) as HE end.
  eapply input_equal;[exact HE|];eapply arity_equal;[exact HK|];eapply length_equal;[exact HN|].
  eapply ArithmeticEnvironmentShiftConstruction.empty;[relax PT|relax PC| |].
  - apply under;exact (variable_bound 1 W G 0 ltac:(lia)).
  - eapply left_equality;[apply symmetry;exact HE|relax PE].
Defined.
Definition extension_step G B W R V S T Z U n k E
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (MT:derives G (model Z S (Succ V) U (Succ Z)))
  (CS:derives G (Le (ArithmeticShiftEnvelopes.limit B) V))
  (CT:derives G (Le (limit B W) Z))
  (HP:derives G (before (property B W T Z U) E))
  (BK:derives G (Le k W)) (BE:derives G (Le E W)) :
  branch scope_extension G W R (Succ B) T (Succ W) (query EnvScope [n;k;E]) (certificate B W Z U n k E).
Proof.
  pose proof (push 4 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 4 W G _ MS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (push 4 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 4 W G _ CS) as PCS;unfold raise in PCS;cbn [rename_formula] in PCS;rewrite ArithmeticShiftEnvelopes.limit_rename in PCS.
  pose proof (push 4 W G _ CT) as PCT;unfold raise in PCT;cbn [rename_formula] in PCT;rewrite limit_rename in PCT.
  pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 4 W G _ BK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
  pose proof (push 4 W G _ BE) as PE;unfold raise in PE;cbn [rename_formula] in PE.
  unfold branch,raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C scope_extension R (Succ B) T (Succ W) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C scope_extension R (Succ B) T (Succ W) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 1 eq_refl (here _ _)) as HK;
    pose proof (argument C scope_extension R (Succ B) T (Succ W) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 2 eq_refl (here _ _)) as HE;
    pose proof (recursive_premise C scope_extension R (Succ B) T (Succ W) (query EnvScope [n;k;E])
      0 (slot EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
    pose proof (external_premise C scope_extension R (Succ B) T (Succ W) (query EnvScope [n;k;E])
      0 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
    assert (IH:derives C (at_code (up 4 B) (up 4 W) (up 4 T) (up 4 Z) (up 4 U) (Var 2)))
      by (eapply prior_value;[relax PP|eapply right_equality;[exact HE|apply first_bound]]);
    pose proof (use_at C (up 4 B) (up 4 W) (up 4 T) (up 4 Z) (up 4 U) (Var 2) (Var 0) (Var 1) IH HC) as Hparent end.
  eapply input_equal;[exact HE|];eapply arity_equal;[exact HK|];eapply length_equal;[exact HN|].
  eapply ArithmeticEnvironmentShiftWitnesses.extension;
    [relax PR|relax PS|relax PT|relax PCS|relax PCT| | | |exact Hparent|exact HA].
  - apply under;exact (variable_bound 4 W G 0 ltac:(lia)).
  - eapply left_equality;[apply symmetry;exact HK|relax PK].
  - eapply left_equality;[apply symmetry;exact HE|relax PE].
Defined.
End ArithmeticEnvironmentShiftSteps.
Print Assumptions ArithmeticEnvironmentShiftSteps.empty_step.
Print Assumptions ArithmeticEnvironmentShiftSteps.extension_step.
