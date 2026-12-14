(** Literal empty/extension cases of normal-environment shift preservation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticNormalCallBounds
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticNormalizedFacts ArithmeticNormalShift ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticEnvironmentInvariantViews ArithmeticNormalEnvironmentShiftSyntax.
Module ArithmeticNormalEnvironmentShiftSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticNormalEnvironmentShiftSyntax.ArithmeticNormalEnvironmentShiftSyntax.
Definition entry_shift G B V W L R N n u v
  (MR:derives G (model B R (Succ B)))
  (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (HB:derives G (bounds B V W L n)) (HV:derives G (Le v W))
  (HN:derives G (fact N (Succ V) Lookup [n;u]))
  (HS:derives G (fact R (Succ B) Shift [Zero;u;v])) : derives G (fact N (Succ V) Lookup [Succ n;v]).
Proof.
  eapply (ArithmeticNormalShift.normal_shift G true V B R N n Zero u v);[exact MR|exact MN|exact HN|exact HS| |].
  - eapply transitive;[apply call_mono;exact HV|eapply and_left;exact HB].
  - eapply transitive;[unfold both_head;apply ArithmeticAdditionOrder.monotone;apply call_mono;exact HV|
      eapply and_left;eapply and_right;exact HB].
Defined.
Definition empty_step G B V W L R N A T n E F
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (HB:derives G (bounds B V W L n)) (BF:derives G (Le F W)) :
  branch shift_empty G W R (Succ B) T (Succ W) (query EnvShift [E;F]) (fact A (Succ L) Context [Succ n;F]).
Proof.
  unfold branch;rewrite raise_zero.
  match goal with |-derives ?C _=>
    pose proof (argument C shift_empty R (Succ B) T (Succ W) (slot EnvShift)
      [atom GEmpty;atom GEmpty] [E;F] 1 eq_refl (here _ _)) as HF;
    assert (HE:derives C (Le (atom GEmpty) W)) end.
  { cbn [nth local_count] in HF;unfold up in HF;rewrite term_identity in HF.
    eapply left_equality;[apply symmetry;exact HF|apply under;exact BF]. }
  cbn [nth local_count] in HF;unfold up in HF;rewrite term_identity in HF.
  match goal with |-derives ?C _=>assert (HN:derives C (ArithmeticEnvironmentInvariantProgram.fact A (Succ L) (Succ n) (atom GEmpty))) end.
  { eapply ArithmeticEnvironmentInvariantConstructors.empty;[apply under;exact MA|].
    eapply transitive;[apply call_mono;exact HE|eapply and_right;eapply and_right;apply under;exact HB]. }
  eapply transport;[|exact HN];split;[apply eq_reflexivity|split;[exact HF|exact tt]].
Defined.
Definition node_step G B V W L R N A T n E F
  (MR:derives G (model B R (Succ B)))
  (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (HB:derives G (bounds B V W L n)) (BF:derives G (Le F W))
  (HP:derives G (before (property W L A T n) E)) (HN:derives G (fact A (Succ L) Context [n;E])) :
  branch shift_extension G W R (Succ B) T (Succ W) (query EnvShift [E;F]) (fact A (Succ L) Context [Succ n;F]).
Proof.
  pose proof (push 4 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 4 W G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (push 4 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (push 4 W G _ HB) as PB;unfold raise in PB;rewrite bounds_rename in PB.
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
    assert (HI:derives C (ArithmeticEnvironmentInvariantProgram.fact (up 4 A) (Succ (up 4 L)) (up 4 n)
      (binary GExtend (Var 0) (Var 1)))) by
      (eapply transport;[|apply under;exact PH];split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]]);
    pose proof (ArithmeticEnvironmentInvariantViews.extension_view C Lookup (up 4 L) (up 4 N) (Succ (up 4 V))
      (up 4 A) (Succ (up 4 L)) (up 4 n) (Var 0) (Var 1) (under _ _ _ PA) HI) as HV;
    assert (HFN:derives C (ArithmeticEnvironmentInvariantProgram.fact (up 4 A) (Succ (up 4 L))
      (Succ (up 4 n)) (binary GExtend (Var 2) (Var 3)))) end.
  { eapply ArithmeticEnvironmentInvariantConstructors.extension;[apply under;exact PA| | |].
    - eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]]|
        eapply and_left;exact HV|exact HX].
    - eapply entry_shift;[apply under;exact PR|apply under;exact PN|apply under;exact PB|
        apply under;exact (variable_bound 4 W G 3 ltac:(lia))|eapply and_right;exact HV|exact HS].
    - eapply transitive;[apply call_mono|eapply and_right;eapply and_right;apply under;exact PB].
      eapply left_equality;[apply symmetry;exact HF|apply under;exact PF]. }
  eapply transport;[|exact HFN];split;[apply eq_reflexivity|split;[exact HF|exact tt]].
Defined.
End ArithmeticNormalEnvironmentShiftSteps.
Print Assumptions ArithmeticNormalEnvironmentShiftSteps.entry_shift.
Print Assumptions ArithmeticNormalEnvironmentShiftSteps.node_step.
