(** Each literal Identity clause constructs the finite Normal entry invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallBounds
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedFacts
  ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentShift ArithmeticNormalIdentitySyntax.
Module ArithmeticNormalIdentitySteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticNormalEnvironmentBounds.ArithmeticNormalEnvironmentBounds ArithmeticNormalIdentitySyntax.ArithmeticNormalIdentitySyntax.
Definition empty_step G B V W L R N A T n F
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (HB:derives G (cover B V W L W)) (BN:derives G (Le n W)) (BF:derives G (Le F W)) :
  branch identity_empty G W R (Succ B) T (Succ W) (query Identity [n;F]) (fact A (Succ L) Context [n;F]).
Proof.
  unfold branch;rewrite raise_zero.
  match goal with |-derives ?C _=>
    pose proof (argument C identity_empty R (Succ B) T (Succ W) (slot Identity)
      [Zero;atom GEmpty] [n;F] 1 eq_refl (here _ _)) as HF;
    assert (HN:derives C (ArithmeticEnvironmentInvariantProgram.fact A (Succ L) n (atom GEmpty))) end.
  { cbn [nth local_count] in HF;unfold up in HF;rewrite term_identity in HF.
    eapply ArithmeticEnvironmentInvariantConstructors.empty;[apply under;exact MA|].
    eapply invariant_head;[apply under;exact HB|apply successor_right;apply under;exact BN|].
    eapply left_equality;[apply symmetry;exact HF|apply under;exact BF]. }
  cbn [nth local_count] in HF;unfold up in HF;rewrite term_identity in HF.
  eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[exact HF|exact tt]].
Defined.
Definition node_step G B V W L R N A T n F
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (cover B V W L W)) (BF:derives G (Le F W))
  (HP:derives G (before (property W L A T) n)) :
  branch identity_extension G W R (Succ B) T (Succ W) (query Identity [n;F]) (fact A (Succ L) Context [n;F]).
Proof.
  pose proof (push 3 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 3 W G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (push 3 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (push 3 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 3 W G _ HB) as PB;unfold raise in PB;rewrite cover_rename in PB.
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
    assert (HC:derives C (Le (binary GExtend (Var 2) (unary TVar (nc 0))) (up 3 W))) by
      (eapply left_equality;[apply symmetry;exact HF|apply under;exact PF]);
    assert (HU:derives C (ArithmeticEnvironmentInvariantProgram.fact (up 3 A) (Succ (up 3 L))
      (Succ (Var 0)) (binary GExtend (Var 2) (unary TVar (nc 0))))) end.
  { eapply ArithmeticEnvironmentInvariantConstructors.extension;[apply under;exact PA| | |].
    - eapply ArithmeticNormalEnvironmentShift.shift_normal;[apply under;exact PR|apply under;exact PN|apply under;exact PA|apply under;exact PT| | |exact HS].
      + eapply lower;[apply under;exact PB|apply under;exact (variable_bound 3 W G 0 ltac:(lia))].
      + eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HN|apply reflexive]]|exact HX].
    - eapply fresh;[apply under;exact PR|apply under;exact PN|apply under;exact PB|
        apply under;exact (variable_bound 3 W G 0 ltac:(lia))|].
      eapply transitive;[apply forget_successor,second_bound|exact HC].
    - eapply invariant_head;[apply under;exact PB|apply successor_monotone;apply under;exact (variable_bound 3 W G 0 ltac:(lia))|exact HC]. }
  eapply transport;[|exact HU];split;[exact HN|split;[exact HF|exact tt]].
Defined.
End ArithmeticNormalIdentitySteps.
Print Assumptions ArithmeticNormalIdentitySteps.empty_step.
Print Assumptions ArithmeticNormalIdentitySteps.node_step.
