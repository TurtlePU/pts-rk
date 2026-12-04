(** Complete bounded induction proves uniqueness of finite identity environments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWitnessAssignments
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNumericFunctionSyntax ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticShiftFunctionality ArithmeticIdentityEnvironmentViews ArithmeticIdentityEnvironmentValues ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticOrderDeductions.
Module ArithmeticIdentityEnvironmentFunctionality.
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
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticIdentityEnvironmentViews.ArithmeticIdentityEnvironmentViews ArithmeticIdentityEnvironmentValues.ArithmeticIdentityEnvironmentValues
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Lemma twice t : shift_term (shift_term t)=up 2 t.
Proof. unfold shift_term,up;rewrite rename_term_comp;reflexivity. Qed.
Lemma past_property W T : past (property W T (Succ W) (slot Identity))=
  before (property (shift_term W) (shift_term T) (Succ (shift_term W)) (slot Identity)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition empty_step G W R d T n F H (HM:derives G (model W R d T (Succ W)))
  (HK:derives G (fact T (Succ W) Identity [n;H])) :
  branch identity_empty G W R d T (Succ W) (query Identity [n;F]) (Eq F H).
Proof.
  unfold branch;rewrite raise_zero.
  match goal with |-derives ?C _=>
    pose proof (argument C identity_empty R d T (Succ W) (slot Identity)
      [Zero;atom GEmpty] [n;F] 0 eq_refl (here _ _)) as HE;
    pose proof (argument C identity_empty R d T (Succ W) (slot Identity)
      [Zero;atom GEmpty] [n;F] 1 eq_refl (here _ _)) as HF end.
  cbn [nth local_count] in HE,HF;unfold up in HE,HF;rewrite term_identity in HE,HF.
  eapply transitivity;[apply symmetry;exact HF|apply symmetry].
  eapply empty_value;[apply under;exact HM|].
  eapply transport;[|apply under;exact HK].
  split;[apply symmetry;exact HE|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition node_step G B W R T n F H (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HP:derives G (before (property W T (Succ W) (slot Identity)) n))
  (HK:derives G (fact T (Succ W) Identity [n;H])) :
  branch identity_extension G W R (Succ B) T (Succ W) (query Identity [n;F]) (Eq F H).
Proof.
  pose proof (push 3 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 3 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 3 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 3 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map] in PK.
  unfold branch.
  match goal with |-derives ?C _=>
    pose proof (argument C identity_extension R (Succ B) T (Succ W) (slot Identity)
      [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))] [n;F] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C identity_extension R (Succ B) T (Succ W) (slot Identity)
      [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))] [n;F] 1 eq_refl (here _ _)) as HF;
    pose proof (recursive_premise C identity_extension R (Succ B) T (Succ W) (query Identity [n;F])
      0 (slot Identity) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HX;
    pose proof (recursive_premise C identity_extension R (Succ B) T (Succ W) (query Identity [n;F])
      1 (slot EnvShift) [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
    assert (HU:derives C (unique (up 3 W) (up 3 T) (Succ (up 3 W)) (slot Identity) (Var 0)))
      by (eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HN|apply reflexive]]);
    assert (HO:derives C (fact (up 3 T) (Succ (up 3 W)) Identity [Succ (Var 0);up 3 H]))
      by (eapply transport;[|apply under;exact PK];split;[apply symmetry;exact HN|split;[apply eq_reflexivity|exact tt]]);
    pose proof (successor_value C (up 3 B) (up 3 W) (up 3 R) (up 3 T)
      (Var 0) (Var 1) (Var 2) (up 3 H) (under _ _ _ PR) (under _ _ _ PM) HU HX HS HO) as EQ end.
  eapply transitivity;[apply symmetry;exact HF|apply symmetry;exact EQ].
Defined.
Definition point_step G B W R T E F H (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HP:derives G (before (property W T (Succ W) (slot Identity)) E))
  (HF:derives G (fact T (Succ W) Identity [E;F]))
  (HK:derives G (fact T (Succ W) Identity [E;H])) : derives G (Eq F H).
Proof. eapply cases;[|exact HM|exact HF].
  split;[exact (empty_step G W R (Succ B) T E F H HM HK)|].
  split;[exact (node_step G B W R T E F H MR HM HP HK)|exact tt]. Defined.
Definition at_step G B W R T E (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HP:derives G (before (property W T (Succ W) (slot Identity)) E)) :
  derives G (unique W T (Succ W) (slot Identity) E).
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
  derives G (All (property W T (Succ W) (slot Identity))).
Proof.
  apply course_of_values;[apply unique_bounded|].
  pose proof (renaming _ _ S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PR|apply under;exact PM|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end.
  apply here.
Defined.
Definition identity_unique G B W R T E F H (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HF:derives G (fact T (Succ W) Identity [E;F]))
  (HK:derives G (fact T (Succ W) Identity [E;H])) : derives G (Eq F H).
Proof.
  pose proof (all_elim G _ E (all_unique G B W R T MR HM)) as HU;rewrite property_inst in HU.
  exact (use_unique G W T E F H HU HF HK).
Defined.
End ArithmeticIdentityEnvironmentFunctionality.
Print Assumptions ArithmeticIdentityEnvironmentFunctionality.all_unique.
Print Assumptions ArithmeticIdentityEnvironmentFunctionality.identity_unique.
