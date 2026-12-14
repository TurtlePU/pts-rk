(** Each literal Identity clause constructs the consecutive-variable invariant at zero. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallBounds
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentConstructors ArithmeticVariableEnvironmentBounds ArithmeticVariableEnvironmentShift ArithmeticVariableIdentitySyntax.
Module ArithmeticVariableIdentitySteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticVariableEnvironmentBounds.ArithmeticVariableEnvironmentBounds ArithmeticVariableIdentitySyntax.ArithmeticVariableIdentitySyntax.
Definition empty_step G B W L R A T n F
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (HC:derives G (cover B W L)) (BF:derives G (Le F W)) :
  branch identity_empty G W R (Succ B) T (Succ W) (query Identity [n;F]) (fact A (Succ L) Context [Zero;F]).
Proof.
  unfold branch;rewrite raise_zero.
  match goal with |-derives ?C _=>
    pose proof (argument C identity_empty R (Succ B) T (Succ W) (slot Identity)
      [Zero;atom GEmpty] [n;F] 1 eq_refl (here _ _)) as HF;
    assert (HN:derives C (ArithmeticVariableEnvironmentProgram.fact A (Succ L) Zero (atom GEmpty))) end.
  { cbn [nth local_count] in HF;unfold up in HF;rewrite term_identity in HF.
    eapply ArithmeticVariableEnvironmentConstructors.empty;[apply under;exact MA|].
    eapply head_bound;[apply under;exact HC|apply zero|].
    eapply left_equality;[apply symmetry;exact HF|apply under;exact BF]. }
  cbn [nth local_count] in HF;unfold up in HF;rewrite term_identity in HF.
  eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[exact HF|exact tt]].
Defined.
Definition node_step G B W L R A T n F
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HC:derives G (cover B W L)) (HZ:derives G (fact R (Succ B) Natural [Zero;Zero]))
  (BF:derives G (Le F W)) (HP:derives G (before (property W L A T) n)) :
  branch identity_extension G W R (Succ B) T (Succ W) (query Identity [n;F]) (fact A (Succ L) Context [Zero;F]).
Proof.
  pose proof (push 3 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 3 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (push 3 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 3 W G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
  pose proof (push 3 W G _ HZ) as PZ;unfold raise in PZ;rewrite fact_rename in PZ;cbn [map rename_term] in PZ.
  pose proof (push 3 W G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
  pose proof (push 3 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold branch,raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C identity_extension R (Succ B) T (Succ W) (slot Identity)
      [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))] [n;F] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C identity_extension R (Succ B) T (Succ W) (slot Identity)
      [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))] [n;F] 1 eq_refl (here _ _)) as HF;
    pose proof (recursive_premise C identity_extension R (Succ B) T (Succ W) (query Identity [n;F])
      0 (slot Identity) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
    pose proof (recursive_premise C identity_extension R (Succ B) T (Succ W) (query Identity [n;F])
      1 (slot EnvShift) [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
    assert (HB:derives C (Le (binary GExtend (Var 2) (unary TVar (nc 0))) (up 3 W))) by
      (eapply left_equality;[apply symmetry;exact HF|apply under;exact PF]);
    assert (HU:derives C (ArithmeticVariableEnvironmentProgram.fact (up 3 A) (Succ (up 3 L))
      Zero (binary GExtend (Var 2) (unary TVar (nc 0))))) end.
  { eapply ArithmeticVariableEnvironmentConstructors.extension;[apply under;exact PA| |apply under;exact PZ|].
    - eapply ArithmeticVariableEnvironmentShift.shift_variables;[apply under;exact PR|apply under;exact PA|apply under;exact PT|apply under;exact PC|apply zero| |exact HS].
      eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HN|apply reflexive]]|exact HX].
    - eapply head_bound;[apply under;exact PC|apply zero|exact HB]. }
  eapply transport;[|exact HU];split;[apply eq_reflexivity|split;[exact HF|exact tt]].
Defined.
End ArithmeticVariableIdentitySteps.
Print Assumptions ArithmeticVariableIdentitySteps.empty_step.
Print Assumptions ArithmeticVariableIdentitySteps.node_step.
