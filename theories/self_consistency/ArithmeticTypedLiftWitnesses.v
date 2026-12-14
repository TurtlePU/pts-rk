(** Assemble actual full-lift lookup and typed-entry witnesses. No lookup
    or replacement success for the lifted environment is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedReplacementLift ArithmeticTypedLiftReplacement ArithmeticTypedClassRecovery ArithmeticTypedShiftLambda ArithmeticTypedLiftEntries ArithmeticTypedLiftLookups.
Module ArithmeticTypedLiftWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition from_entry G P S J V T K r k C n D E A Y B Cnew Dnew i u
 (MP:derives G (conditions P))
 (MS:derives G (ArithmeticTypingShiftSetup.conditions S))
 (CB:derives G (Le (syntax_bound P) (ArithmeticTypingShiftSetup.src_bound S)))
 (CN:derives G (Le (normal_bound P) (ArithmeticTypingShiftSetup.src_bound S)))
 (MJ:derives G (conditions J))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound S) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound S) (normal_bound J)))
 (MV:derives G (ArithmeticWorkerConstructionSetup.conditions V))
 (MT:derives G (ArithmeticTypingShiftSetup.conditions T))
 (MK:derives G (conditions K))
 (CH:derives G (ArithmeticTypedReplacementLift.cover V T))
 (DO:derives G (Le (ArithmeticTypingShiftSetup.out_bound T) (syntax_bound K)))
 (DA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound T) (normal_bound K)))
 (DW:derives G (Le (ArithmeticWorkerConstructionSetup.destination_bound V) (worker_bound K)))
 (DS:derives G (Le (syntax_bound (ArithmeticWorkerConstructionSetup.source V)) (ArithmeticTypingShiftSetup.src_bound T)))
 (DN:derives G (Le (normal_bound (ArithmeticWorkerConstructionSetup.source V)) (ArithmeticTypingShiftSetup.src_bound T)))
 (CJ:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport V)) (syntax_bound J)))
 (NE:derives G (ArithmeticWorkerConstructionSyntax.source_environment V n E))
 (HF:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (ArithmeticWorkerConstructionSetup.lifts V) E Y))
 (HR:derives G (ArithmeticWorkerConstructionSyntax.rooted V n (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 (BS:derives G (Le B (ArithmeticWorkerConstructionSyntax.range_bound V)))
 (HA:derives G (ArithmeticWorkerConstructionSyntax.shifted V Zero A B))
 (HD:derives G (ArithmeticTypedReplacementLift.insertion T n D Dnew))
 (HI:derives G (ArithmeticContextInsertionSyntax.insertion (ArithmeticTypingShiftSetup.insert_table S) (Succ (ArithmeticTypingShiftSetup.context_bound S)) k C Zero Cnew))
 (HG:derives G (get (ArithmeticWorkerConstructionSetup.source V) E i u))
 (HE:derives G (entry P (ArithmeticWorkerConstructionSetup.source V) r k C n D E A u)) : derives G
 (witness J K r (Succ k) Cnew (Succ n) Dnew (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i) B).
Proof.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticTypingShiftSetup.conditions_rename in PMS;cbn [map rename_term] in PMS.
 pose proof (renaming _ _ Datatypes.S CB) as PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB.
 pose proof (renaming _ _ Datatypes.S CN) as PCN;cbn [rename_formula] in PCN;cbn [map rename_term] in PCN.
 pose proof (renaming _ _ Datatypes.S MJ) as PMJ;rewrite conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (renaming _ _ Datatypes.S CO) as PCO;cbn [rename_formula] in PCO;cbn [map rename_term] in PCO.
 pose proof (renaming _ _ Datatypes.S CA) as PCA;cbn [rename_formula] in PCA;cbn [map rename_term] in PCA.
 pose proof (renaming _ _ Datatypes.S MV) as PMV;rewrite ArithmeticWorkerConstructionSetup.conditions_rename in PMV;cbn [map rename_term] in PMV.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticTypingShiftSetup.conditions_rename in PMT;cbn [map rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MK) as PMK;rewrite conditions_rename in PMK;cbn [map rename_term] in PMK.
 pose proof (renaming _ _ Datatypes.S CH) as PCH;rewrite ArithmeticTypedReplacementLift.cover_rename in PCH;cbn [map rename_term] in PCH.
 pose proof (renaming _ _ Datatypes.S DO) as PDO;cbn [rename_formula] in PDO;cbn [map rename_term] in PDO.
 pose proof (renaming _ _ Datatypes.S DA) as PDA;cbn [rename_formula] in PDA;cbn [map rename_term] in PDA.
 pose proof (renaming _ _ Datatypes.S DW) as PDW;cbn [rename_formula] in PDW;cbn [map rename_term] in PDW.
 pose proof (renaming _ _ Datatypes.S DS) as PDS;cbn [rename_formula] in PDS;cbn [map rename_term] in PDS.
 pose proof (renaming _ _ Datatypes.S DN) as PDN;cbn [rename_formula] in PDN;cbn [map rename_term] in PDN.
 pose proof (renaming _ _ Datatypes.S CJ) as PCJ;cbn [rename_formula] in PCJ;cbn [map rename_term] in PCJ.
 pose proof (renaming _ _ Datatypes.S NE) as PNE;rewrite ArithmeticWorkerConstructionSyntax.source_environment_rename in PNE;cbn [map rename_term] in PNE.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticIteratedEnvironmentSyntax.envshift_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite ArithmeticWorkerConstructionSyntax.rooted_rename in PHR;cbn [map rename_term] in PHR.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;rewrite ArithmeticWorkerConstructionSyntax.shifted_rename in PHA;cbn [map rename_term] in PHA.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;rewrite ArithmeticTypedReplacementLift.insertion_rename in PHD;cbn [map rename_term] in PHD.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite ArithmeticContextInsertionSyntax.insertion_rename in PHI;cbn [map rename_term] in PHI.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite entry_rename in PHE;cbn [map rename_term] in PHE.
 eapply ex_elim;[exact (ArithmeticTypedLiftLookups.construct G V K n E Y i u MV MK
  (ArithmeticTypedLiftReplacement.syntax_cover G V T K MT CH DO) DW HR HF HG)|].
 unfold shift_formula;rewrite witness_rename;cbn [rename_term];rewrite ArithmeticLiftedEnvironmentSyntax.lifted_rename.
 eapply ArithmeticTypedEnvironment.witness_intro;[eapply and_left;eapply and_right;apply here|].
 eapply (ArithmeticTypedLiftEntries.lift _ (rename_parameters Datatypes.S P) (ArithmeticTypingShiftSetup.rename_parameters Datatypes.S S) (rename_parameters Datatypes.S J) (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S V) (ArithmeticTypingShiftSetup.rename_parameters Datatypes.S T) (rename_parameters Datatypes.S K));
 [relax PMP|relax PMS|relax PCB|relax PCN|relax PMJ|relax PCO|relax PCA|relax PMV|relax PMT|relax PMK|relax PCH|relax PDO|relax PDA|relax PDW|relax PDS|relax PDN|relax PCJ|
 relax PNE|relax PHF|relax PHR|relax PBS|relax PHA|relax PHD|
 eapply and_right;eapply and_right;apply here|relax PHI|relax PHE].
Defined.
Definition construct G P S J V T K r k C n D E A Y B Cnew Dnew i
 (MP:derives G (conditions P))
 (MS:derives G (ArithmeticTypingShiftSetup.conditions S))
 (CB:derives G (Le (syntax_bound P) (ArithmeticTypingShiftSetup.src_bound S)))
 (CN:derives G (Le (normal_bound P) (ArithmeticTypingShiftSetup.src_bound S)))
 (MJ:derives G (conditions J))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound S) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound S) (normal_bound J)))
 (MV:derives G (ArithmeticWorkerConstructionSetup.conditions V))
 (MT:derives G (ArithmeticTypingShiftSetup.conditions T))
 (MK:derives G (conditions K))
 (CH:derives G (ArithmeticTypedReplacementLift.cover V T))
 (DO:derives G (Le (ArithmeticTypingShiftSetup.out_bound T) (syntax_bound K)))
 (DA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound T) (normal_bound K)))
 (DW:derives G (Le (ArithmeticWorkerConstructionSetup.destination_bound V) (worker_bound K)))
 (DS:derives G (Le (syntax_bound (ArithmeticWorkerConstructionSetup.source V)) (ArithmeticTypingShiftSetup.src_bound T)))
 (DN:derives G (Le (normal_bound (ArithmeticWorkerConstructionSetup.source V)) (ArithmeticTypingShiftSetup.src_bound T)))
 (CJ:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport V)) (syntax_bound J)))
 (NE:derives G (ArithmeticWorkerConstructionSyntax.source_environment V n E))
 (HF:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (ArithmeticWorkerConstructionSetup.lifts V) E Y))
 (HR:derives G (ArithmeticWorkerConstructionSyntax.rooted V n (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 (BS:derives G (Le B (ArithmeticWorkerConstructionSyntax.range_bound V)))
 (HA:derives G (ArithmeticWorkerConstructionSyntax.shifted V Zero A B))
 (HD:derives G (ArithmeticTypedReplacementLift.insertion T n D Dnew))
 (HI:derives G (ArithmeticContextInsertionSyntax.insertion (ArithmeticTypingShiftSetup.insert_table S) (Succ (ArithmeticTypingShiftSetup.context_bound S)) k C Zero Cnew))
 (HE:derives G (witness P (ArithmeticWorkerConstructionSetup.source V) r k C n D E i A)) : derives G
 (witness J K r (Succ k) Cnew (Succ n) Dnew (ArithmeticLiftedEnvironmentSyntax.lifted Y) (Succ i) B).
Proof.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticTypingShiftSetup.conditions_rename in PMS;cbn [map rename_term] in PMS.
 pose proof (renaming _ _ Datatypes.S CB) as PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB.
 pose proof (renaming _ _ Datatypes.S CN) as PCN;cbn [rename_formula] in PCN;cbn [map rename_term] in PCN.
 pose proof (renaming _ _ Datatypes.S MJ) as PMJ;rewrite conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (renaming _ _ Datatypes.S CO) as PCO;cbn [rename_formula] in PCO;cbn [map rename_term] in PCO.
 pose proof (renaming _ _ Datatypes.S CA) as PCA;cbn [rename_formula] in PCA;cbn [map rename_term] in PCA.
 pose proof (renaming _ _ Datatypes.S MV) as PMV;rewrite ArithmeticWorkerConstructionSetup.conditions_rename in PMV;cbn [map rename_term] in PMV.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticTypingShiftSetup.conditions_rename in PMT;cbn [map rename_term] in PMT.
 pose proof (renaming _ _ Datatypes.S MK) as PMK;rewrite conditions_rename in PMK;cbn [map rename_term] in PMK.
 pose proof (renaming _ _ Datatypes.S CH) as PCH;rewrite ArithmeticTypedReplacementLift.cover_rename in PCH;cbn [map rename_term] in PCH.
 pose proof (renaming _ _ Datatypes.S DO) as PDO;cbn [rename_formula] in PDO;cbn [map rename_term] in PDO.
 pose proof (renaming _ _ Datatypes.S DA) as PDA;cbn [rename_formula] in PDA;cbn [map rename_term] in PDA.
 pose proof (renaming _ _ Datatypes.S DW) as PDW;cbn [rename_formula] in PDW;cbn [map rename_term] in PDW.
 pose proof (renaming _ _ Datatypes.S DS) as PDS;cbn [rename_formula] in PDS;cbn [map rename_term] in PDS.
 pose proof (renaming _ _ Datatypes.S DN) as PDN;cbn [rename_formula] in PDN;cbn [map rename_term] in PDN.
 pose proof (renaming _ _ Datatypes.S CJ) as PCJ;cbn [rename_formula] in PCJ;cbn [map rename_term] in PCJ.
 pose proof (renaming _ _ Datatypes.S NE) as PNE;rewrite ArithmeticWorkerConstructionSyntax.source_environment_rename in PNE;cbn [map rename_term] in PNE.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticIteratedEnvironmentSyntax.envshift_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite ArithmeticWorkerConstructionSyntax.rooted_rename in PHR;cbn [map rename_term] in PHR.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;rewrite ArithmeticWorkerConstructionSyntax.shifted_rename in PHA;cbn [map rename_term] in PHA.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;rewrite ArithmeticTypedReplacementLift.insertion_rename in PHD;cbn [map rename_term] in PHD.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite ArithmeticContextInsertionSyntax.insertion_rename in PHI;cbn [map rename_term] in PHI.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite witness_rename;cbn [rename_term];rewrite ArithmeticLiftedEnvironmentSyntax.lifted_rename.
 eapply (from_entry _ (rename_parameters Datatypes.S P) (ArithmeticTypingShiftSetup.rename_parameters Datatypes.S S) (rename_parameters Datatypes.S J) (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S V) (ArithmeticTypingShiftSetup.rename_parameters Datatypes.S T) (rename_parameters Datatypes.S K));
 [relax PMP|relax PMS|relax PCB|relax PCN|relax PMJ|relax PCO|relax PCA|relax PMV|relax PMT|relax PMK|relax PCH|relax PDO|relax PDA|relax PDW|relax PDS|relax PDN|relax PCJ|relax PNE|relax PHF|relax PHR|relax PBS|relax PHA|relax PHD|relax PHI|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticTypedLiftWitnesses.
Print Assumptions ArithmeticTypedLiftWitnesses.construct.
