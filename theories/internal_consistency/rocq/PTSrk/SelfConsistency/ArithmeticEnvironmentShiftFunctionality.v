(** Arbitrary accepted finite-environment shifts expose the shifted parent
    and the actual original Shift of the newest value. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWitnessAssignments
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNumericFunctionSyntax ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticShiftFunctionality ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticOrderDeductions.
Module ArithmeticEnvironmentShiftFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticNumericFunctionSyntax.ArithmeticNumericFunctionSyntax
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticEnvironmentShiftView.ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues.ArithmeticEnvironmentShiftValues
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Lemma twice t : shift_term (shift_term t)=up 2 t.
Proof. unfold shift_term,up;rewrite rename_term_comp;reflexivity. Qed.
Lemma past_property W T : past (property W T (Succ W) (slot EnvShift))=
  before (property (shift_term W) (shift_term T) (Succ (shift_term W)) (slot EnvShift)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition empty_step G W R d T E F H (HM:derives G (model W R d T (Succ W)))
  (HK:derives G (fact T (Succ W) EnvShift [E;H])) :
  branch shift_empty G W R d T (Succ W) (query EnvShift [E;F]) (Eq F H).
Proof.
  unfold branch;rewrite raise_zero.
  match goal with |-derives ?C _=>
    pose proof (argument C shift_empty R d T (Succ W) (slot EnvShift)
      [atom GEmpty;atom GEmpty] [E;F] 0 eq_refl (here _ _)) as HE;
    pose proof (argument C shift_empty R d T (Succ W) (slot EnvShift)
      [atom GEmpty;atom GEmpty] [E;F] 1 eq_refl (here _ _)) as HF end.
  cbn [nth local_count] in HE,HF;unfold up in HE,HF;rewrite term_identity in HE,HF.
  eapply transitivity;[apply symmetry;exact HF|apply symmetry].
  eapply empty_value;[apply under;exact HM|].
  eapply transport;[|apply under;exact HK].
  split;[apply symmetry;exact HE|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition node_step G B W R T E F H (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HP:derives G (before (property W T (Succ W) (slot EnvShift)) E))
  (HK:derives G (fact T (Succ W) EnvShift [E;H])) :
  branch shift_extension G W R (Succ B) T (Succ W) (query EnvShift [E;F]) (Eq F H).
Proof.
  pose proof (push 4 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 4 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 4 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map] in PK.
  unfold branch.
  match goal with |-derives ?C _=>
    pose proof (argument C shift_extension R (Succ B) T (Succ W) (slot EnvShift)
      [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 0 eq_refl (here _ _)) as HE;
    pose proof (argument C shift_extension R (Succ B) T (Succ W) (slot EnvShift)
      [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 1 eq_refl (here _ _)) as HF;
    pose proof (recursive_premise C shift_extension R (Succ B) T (Succ W) (query EnvShift [E;F])
      0 (slot EnvShift) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
    pose proof (external_premise C shift_extension R (Succ B) T (Succ W) (query EnvShift [E;F])
      0 Shift [Zero;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
    assert (HU:derives C (unique (up 4 W) (up 4 T) (Succ (up 4 W)) (slot EnvShift) (Var 0)))
      by (eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]]);
    assert (HO:derives C (fact (up 4 T) (Succ (up 4 W)) EnvShift
      [binary GExtend (Var 0) (Var 1);up 4 H]))
      by (eapply transport;[|apply under;exact PK];split;[apply symmetry;exact HE|split;[apply eq_reflexivity|exact tt]]);
    pose proof (node_value C (up 4 B) (up 4 W) (up 4 R) (up 4 T)
      (Var 0) (Var 1) (up 4 H) (Var 2) (Var 3) (under _ _ _ PR) (under _ _ _ PM) HU HX HS HO) as EQ end.
  eapply transitivity;[apply symmetry;exact HF|apply symmetry;exact EQ].
Defined.
Definition point_step G B W R T E F H (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HP:derives G (before (property W T (Succ W) (slot EnvShift)) E))
  (HF:derives G (fact T (Succ W) EnvShift [E;F]))
  (HK:derives G (fact T (Succ W) EnvShift [E;H])) : derives G (Eq F H).
Proof. eapply cases;[|exact HM|exact HF].
  split;[exact (empty_step G W R (Succ B) T E F H HM HK)|].
  split;[exact (node_step G B W R T E F H MR HM HP HK)|exact tt]. Defined.
Definition at_step G B W R T E (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HP:derives G (before (property W T (Succ W) (slot EnvShift)) E)) :
  derives G (unique W T (Succ W) (slot EnvShift) E).
Proof.
  pose proof (push 2 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold unique;rewrite !twice.
  apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax PR|relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_unique G B W R T (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W))) :
  derives G (All (property W T (Succ W) (slot EnvShift))).
Proof.
  apply course_of_values;[apply unique_bounded|].
  pose proof (renaming _ _ S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PR|apply under;exact PM|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end.
  apply here.
Defined.
Definition shift_unique G B W R T E F H (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HF:derives G (fact T (Succ W) EnvShift [E;F]))
  (HK:derives G (fact T (Succ W) EnvShift [E;H])) : derives G (Eq F H).
Proof.
  pose proof (all_elim G _ E (all_unique G B W R T MR HM)) as HU;rewrite property_inst in HU.
  exact (use_unique G W T E F H HU HF HK).
Defined.
End ArithmeticEnvironmentShiftFunctionality.
Print Assumptions ArithmeticEnvironmentShiftFunctionality.all_unique.
Print Assumptions ArithmeticEnvironmentShiftFunctionality.shift_unique.
