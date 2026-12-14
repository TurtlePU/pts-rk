(** Construct raw interchange models and the elementary readback square internally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticReadbackSupportSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData.
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticRawReplacementProgram
 ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticBoundedClauseSyntax
 ArithmeticWitnessAssignments ArithmeticOrderDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticUniformRawInterchange
 ArithmeticUniformSubstitutionReadback ArithmeticRawReadbackPackage ArithmeticRawInterchangeSyntax
 ArithmeticOriginalModelExistence ArithmeticHereditaryFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryCarrier ArithmeticRawReplacementCarrier ArithmeticSharedEnvironmentCarrier
 ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticReadbackForwardAdapter ArithmeticForwardTransitionBounds ArithmeticForwardReservoir
 ArithmeticFixedTowerReserve ArithmeticHistoryStandardBounds ArithmeticHistoryStandardStart
 ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticReadbackCommonChain.
From PTSrk.SelfConsistency Require Import ArithmeticElementarySubstitutionReadbackSyntax ArithmeticElementarySubstitutionReadback ArithmeticElementarySubstitutionSquareSyntax ArithmeticElementaryForwardCapacity.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryReplacementSquareSyntax.
Module ArithmeticElementaryReplacementSquareModels.


Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Import ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Import ArithmeticElementaryReplacementSquareSyntax.ArithmeticElementaryReplacementSquareSyntax.
Definition with_models G f g P F J V
 (HI:derives G (data f)) (HP:derives G (points f g))
 (MP:derives G (model (base f) P (Succ (base f))))
 (MF:derives G (ArithmeticHereditaryFacts.model (f 2) P (Succ (base f)) F (Succ (f 2))))
 (MJ:derives G (ArithmeticRawReplacementProgram.model (raw f) P (Succ (base f)) J (Succ (raw f))))
 (MV:derives G (model (completion f) V (Succ (completion f)))) : derives G (output f).
Proof.
 pose proof (body G f g HP) as HB.
 pose proof (argument G f g HP) as HA.
 pose proof (contractum G f g HP) as HC.
 pose proof (original G f HI) as MR.
 pose proof (environment G f HI) as MH.
 assert (SUB:derives G (ArithmeticUniformRawInterchange.output (interchange f P F J (completion f) V g))).
 { apply ArithmeticUniformRawInterchange.construct.
   apply and_intro;[exact MP|apply and_intro;[exact MF|apply and_intro;[exact MJ|]]].
   apply and_intro;[exact (ArithmeticHereditaryCarrier.two_model_fact G (f 2) (f 2) (f 0) (base f) (f 1) P (f 3) F
    ArithmeticHereditaryProgram.EnvScope [f 4;f 5;f 6] (reflexive G _) (base_0 G f) MR MP MH MF (environment_scope G f HI))|].
   apply and_intro;[eapply ArithmeticModelCarrier.original_fact;[apply base_0|exact MR|exact MP|exact (argument_scope G f HI)]|].
   apply and_intro;[eapply ArithmeticModelCarrier.original_fact;[apply base_0|exact MR|exact MP|exact (body_scope G f HI)]|].
   apply and_intro;[eapply ArithmeticModelCarrier.original_fact;[apply base_0|exact MR|exact MP|exact (source_substitution G f HI)]|].
   apply and_intro;[exact (ArithmeticSharedEnvironmentCarrier.map_to_raw G (f 2) (raw f) (f 0) (base f) (f 1) P (f 3) J
    (f 6) (f 7) (raw_0 G f) (base_0 G f) MR MP MH MJ (environment_shift G f HI))|].
   apply and_intro;[eapply ArithmeticRawReplacementCarrier.two_model_fact;
    [apply raw_3|apply base_3|eapply and_left;exact HC|exact MP|
     eapply and_left;do 2 eapply and_right;exact HC|exact MJ|eapply and_left;do 4 eapply and_right;exact HC]|].
   apply and_intro;[eapply ArithmeticRawReplacementCarrier.two_model_fact;
    [apply raw_1|apply base_1|eapply and_left;exact HB|exact MP|
     eapply and_left;do 2 eapply and_right;exact HB|exact MJ|eapply and_left;do 4 eapply and_right;exact HB]|].
   apply and_intro;[eapply ArithmeticRawReplacementCarrier.two_model_fact;
    [apply raw_2|apply base_2|eapply and_left;exact HA|exact MP|
     eapply and_left;do 2 eapply and_right;exact HA|exact MJ|eapply and_left;do 4 eapply and_right;exact HA]|].
   apply and_intro;[exact MV|apply reflexive]. }
 rewrite (output_instance f V g).
 apply ArithmeticElementarySubstitutionReadback.construct.
 apply and_intro;[apply and_intro;[eapply and_left;exact HB|apply and_intro;
  [eapply and_left;eapply and_right;exact HB|do 6 apply and_right in HB;exact HB]]|].
 apply and_intro;[apply and_intro;[eapply and_left;exact HA|apply and_intro;
  [eapply and_left;eapply and_right;exact HA|do 6 apply and_right in HA;exact HA]]|].
 apply and_intro;[apply and_intro;[eapply and_left;exact HC|apply and_intro;
  [eapply and_left;eapply and_right;exact HC|do 6 apply and_right in HC;exact HC]]|].
 apply and_intro;[exact MV|apply and_intro;[exact SUB|]].
 exact (destination_models G f HI).
Defined.
Definition with_raw G f g P F J
 (HI:derives G (data f)) (HP:derives G (points f g))
 (MP:derives G (model (base f) P (Succ (base f))))
 (MF:derives G (ArithmeticHereditaryFacts.model (f 2) P (Succ (base f)) F (Succ (f 2))))
 (MJ:derives G (ArithmeticRawReplacementProgram.model (raw f) P (Succ (base f)) J (Succ (raw f))))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite data_rename in PI.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite points_rename in PP.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite model_rename in PMP;cbn [rename_term] in PMP;rewrite !base_rename in PMP.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticHereditaryFacts.model_rename in PMF;cbn [rename_term] in PMF;rewrite !base_rename in PMF.
 pose proof (renaming _ _ Datatypes.S MJ) as PMJ;rewrite ArithmeticRawReplacementProgram.model_rename in PMJ;cbn [rename_term] in PMJ;rewrite !raw_rename,!base_rename in PMJ.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (completion f) (Succ (completion f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;
 rewrite ?completion_rename,?base_rename,?raw_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply (with_models _ (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term P) (shift_term F) (shift_term J) (Var 0));
 [apply under;exact PI|apply under;exact PP|apply under;exact PMP|apply under;exact PMF|apply under;exact PMJ|eapply and_right;apply here].
Defined.
Definition with_environment G f g P F
 (HI:derives G (data f)) (HP:derives G (points f g))
 (MP:derives G (model (base f) P (Succ (base f))))
 (MF:derives G (ArithmeticHereditaryFacts.model (f 2) P (Succ (base f)) F (Succ (f 2))))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite data_rename in PI.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite points_rename in PP.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite model_rename in PMP;cbn [rename_term] in PMP;rewrite !base_rename in PMP.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticHereditaryFacts.model_rename in PMF;cbn [rename_term] in PMF;rewrite !base_rename in PMF.
 pose proof (ArithmeticRawReplacementProgram.exists_model G (raw f) P (Succ (base f)) (Succ (raw f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;
 rewrite ?completion_rename,?base_rename,?raw_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply (with_raw _ (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term P) (shift_term F) (Var 0));
 [apply under;exact PI|apply under;exact PP|apply under;exact PMP|apply under;exact PMF|eapply and_right;apply here].
Defined.
Definition with_base G f g P
 (HI:derives G (data f)) (HP:derives G (points f g))
 (MP:derives G (model (base f) P (Succ (base f))))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite data_rename in PI.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite points_rename in PP.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite model_rename in PMP;cbn [rename_term] in PMP;rewrite !base_rename in PMP.
 pose proof (ArithmeticHereditaryFacts.exists_model G (f 2) P (Succ (base f)) (Succ (f 2))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;
 rewrite ?completion_rename,?base_rename,?raw_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply (with_environment _ (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term P) (Var 0));
 [apply under;exact PI|apply under;exact PP|apply under;exact PMP|eapply and_right;apply here].
Defined.
Definition from_points G f g
 (HI:derives G (data f)) (HP:derives G (points f g))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite data_rename in PI.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite points_rename in PP.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (base f) (Succ (base f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;
 rewrite ?completion_rename,?base_rename,?raw_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply (with_base _ (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (Var 0));
 [apply under;exact PI|apply under;exact PP|eapply and_right;apply here].
Defined.
End ArithmeticElementaryReplacementSquareModels.
Print Assumptions ArithmeticElementaryReplacementSquareModels.from_points.
