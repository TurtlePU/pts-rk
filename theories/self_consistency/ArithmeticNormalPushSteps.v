(** Literal Push clauses preserve Normal entries at the actual cutoff plus
    ambient context size. The zero clause uses the proved identity theorem. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedFacts
  ArithmeticEnvironmentInvariantProgram ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentConstructors ArithmeticNormalPushSyntax.
Module ArithmeticNormalPushSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticNormalEnvironmentBounds.ArithmeticNormalEnvironmentBounds ArithmeticNormalPushSyntax.ArithmeticNormalPushSyntax.
Definition identity_cover G B V W L (HB:derives G (cover B V W L (Add W W))) : derives G (cover B V W L W).
Proof. apply and_intro;[eapply and_left;exact HB|eapply lower;[exact HB|apply extend_right]]. Defined.
Definition base_scope G m n (HM:derives G (Eq Zero m)) : derives G (Eq n (Add m n)).
Proof. eapply transitivity;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply addition;[exact HM|apply eq_reflexivity]]. Defined.
Definition base_step G B V W L R N A T m n u F
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (cover B V W L (Add W W))) (BF:derives G (Le F W))
  (HU:derives G (fact N (Succ V) Lookup [n;u])) :
  branch push_zero G W R (Succ B) T (Succ W) (query Push [m;n;u;F]) (fact A (Succ L) Context [Add m n;F]).
Proof.
  pose proof (push 3 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 3 W G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (push 3 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (push 3 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 3 W G _ HB) as PB;unfold raise in PB;rewrite cover_rename in PB;cbn [rename_term] in PB.
  pose proof (push 3 W G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
  pose proof (push 3 W G _ HU) as PU;unfold raise in PU;rewrite fact_rename in PU;cbn [map] in PU.
  unfold branch,raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C push_zero R (Succ B) T (Succ W) (slot Push)
      [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 1)] [m;n;u;F] 0 eq_refl (here _ _)) as HM;
    pose proof (argument C push_zero R (Succ B) T (Succ W) (slot Push)
      [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 1)] [m;n;u;F] 1 eq_refl (here _ _)) as HN;
    pose proof (argument C push_zero R (Succ B) T (Succ W) (slot Push)
      [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 1)] [m;n;u;F] 2 eq_refl (here _ _)) as HV;
    pose proof (argument C push_zero R (Succ B) T (Succ W) (slot Push)
      [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 1)] [m;n;u;F] 3 eq_refl (here _ _)) as HF;
    pose proof (recursive_premise C push_zero R (Succ B) T (Succ W) (query Push [m;n;u;F])
      0 (slot Identity) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HI;
    assert (HE:derives C (fact (up 3 A) (Succ (up 3 L)) Context [Var 0;up 3 F])) end.
  { eapply ArithmeticNormalEnvironmentConstructors.from_identity;[apply under;exact PR|apply under;exact PN|apply under;exact PA|
      apply under;exact PT|apply identity_cover;apply under;exact PB|apply under;exact PF| |exact HI|apply symmetry;exact HF].
    eapply transport;[|apply under;exact PU];split;[apply symmetry;exact HN|split;[apply symmetry;exact HV|exact tt]]. }
  eapply transport;[|exact HE];split;[eapply transitivity;[exact HN|apply base_scope;exact HM]|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition node_step G B V W L R N A T m n u F
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (cover B V W L (Add W W))) (BF:derives G (Le F W))
  (HP:derives G (before (property W L A T n u) m)) :
  branch push_successor G W R (Succ B) T (Succ W) (query Push [m;n;u;F]) (fact A (Succ L) Context [Add m n;F]).
Proof.
  pose proof (push 5 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 5 W G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (push 5 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (push 5 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 5 W G _ HB) as PB;unfold raise in PB;rewrite cover_rename in PB;cbn [rename_term] in PB.
  pose proof (push 5 W G _ BF) as PF;unfold raise in PF;cbn [rename_formula] in PF.
  pose proof (push 5 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold branch,raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C push_successor R (Succ B) T (Succ W) (slot Push)
      [Succ (Var 0);Var 1;Var 2;binary GExtend (Var 4) (unary TVar (nc 0))] [m;n;u;F] 0 eq_refl (here _ _)) as HM;
    pose proof (argument C push_successor R (Succ B) T (Succ W) (slot Push)
      [Succ (Var 0);Var 1;Var 2;binary GExtend (Var 4) (unary TVar (nc 0))] [m;n;u;F] 1 eq_refl (here _ _)) as HN;
    pose proof (argument C push_successor R (Succ B) T (Succ W) (slot Push)
      [Succ (Var 0);Var 1;Var 2;binary GExtend (Var 4) (unary TVar (nc 0))] [m;n;u;F] 2 eq_refl (here _ _)) as HU;
    pose proof (argument C push_successor R (Succ B) T (Succ W) (slot Push)
      [Succ (Var 0);Var 1;Var 2;binary GExtend (Var 4) (unary TVar (nc 0))] [m;n;u;F] 3 eq_refl (here _ _)) as HF;
    pose proof (recursive_premise C push_successor R (Succ B) T (Succ W) (query Push [m;n;u;F])
      0 (slot Push) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
    pose proof (recursive_premise C push_successor R (Succ B) T (Succ W) (query Push [m;n;u;F])
      1 (slot EnvShift) [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
    assert (HC:derives C (fact (up 5 T) (Succ (up 5 W)) (slot Push) [Var 0;up 5 n;up 5 u;Var 3])) by
      (eapply transport;[|exact HX];split;[apply eq_reflexivity|split;[exact HN|split;[exact HU|split;[apply eq_reflexivity|exact tt]]]]);
    assert (HE:derives C (fact (up 5 A) (Succ (up 5 L)) Context
      [Succ (Add (Var 0) (up 5 n));binary GExtend (Var 4) (unary TVar (nc 0))])) end.
  { eapply ArithmeticNormalEnvironmentConstructors.lifted_normal;[apply under;exact PR|apply under;exact PN|apply under;exact PA|apply under;exact PT|
      apply under;exact PB| | | |exact HS].
    - apply ArithmeticAdditionOrder.monotone;[apply under;exact (variable_bound 5 W G 0 ltac:(lia))|].
      eapply left_equality;[exact HN|apply under;exact (variable_bound 5 W G 1 ltac:(lia))].
    - eapply left_equality;[apply symmetry;exact HF|apply under;exact PF].
    - eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HM|apply reflexive]]|exact HC]. }
  eapply transport;[|exact HE];split;[|split;[exact HF|exact tt]].
  eapply transitivity;[apply symmetry,left_successor|apply addition;[exact HM|apply eq_reflexivity]].
Defined.
End ArithmeticNormalPushSteps.
Print Assumptions ArithmeticNormalPushSteps.base_step.
Print Assumptions ArithmeticNormalPushSteps.node_step.
