(** Export constructed replacement readback to its three actual models,
    raw output, input-derived output bound, Scope and literal ReadN. All unused
    helper tables and mass witnesses are eliminated locally. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticRawReadbackPackage ArithmeticReadbackWitness
 ArithmeticJointReadbackInitialSetup ArithmeticJointReadbackInitialApplication
 ArithmeticJointReadbackReplacementPackage ArithmeticJointReadbackOutputPackage
 ArithmeticJointReadbackResources ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticClauseAssignments.
Module ArithmeticJointReadbackExport.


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
Definition template B V M Q:=ArithmeticJointReadbackInitialSetup.parameters B V M Q
 Zero Zero Zero Zero Zero Zero Zero Zero Zero.
Lemma template_rename B V M Q rho : ArithmeticJointReadbackSetup.rename_parameters rho (template B V M Q)=
 template (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q).
Proof. unfold template;rewrite ArithmeticJointReadbackInitialSetup.parameters_rename;reflexivity. Qed.
Definition original B V M Q:=ArithmeticJointReadbackSetup.syntax_bound (template B V M Q).
Lemma original_rename B V M Q rho : rename_term rho (original B V M Q)=original (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q).
Proof. exact (f_equal ArithmeticJointReadbackSetup.syntax_bound (template_rename B V M Q rho)). Qed.
Definition normal B V M Q:=ArithmeticJointReadbackSetup.normal_bound (template B V M Q).
Lemma normal_rename B V M Q rho : rename_term rho (normal B V M Q)=normal (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q).
Proof. exact (f_equal ArithmeticJointReadbackSetup.normal_bound (template_rename B V M Q rho)). Qed.
Definition raw B V M Q:=ArithmeticJointReadbackSetup.map_bound (template B V M Q).
Lemma raw_rename B V M Q rho : rename_term rho (raw B V M Q)=raw (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q).
Proof. exact (f_equal ArithmeticJointReadbackSetup.map_bound (template_rename B V M Q rho)). Qed.
Definition storage B V M Q A:=Add (ArithmeticJointReadbackOutputPackage.storage B V M Q) (Add A (normal B V M Q)).
Lemma storage_rename B V M Q A rho : rename_term rho (storage B V M Q A)=storage (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho A).
Proof. unfold storage;cbn [rename_term];rewrite ArithmeticJointReadbackOutputPackage.storage_rename,normal_rename;reflexivity. Qed.
Definition models_bound G B V M Q A : derives G (Le (ArithmeticJointReadbackOutputPackage.storage B V M Q) (storage B V M Q A)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition output_bound G B V M Q A : derives G (Le A (storage B V M Q A)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition certificate_bound G B V M Q A : derives G (Le (normal B V M Q) (storage B V M Q A)).
Proof. eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition package B V M Q A n E t v:=ArithmeticRawReadbackPackage.package (storage B V M Q A)
 (original B V M Q) (normal B V M Q) (raw B V M Q) A n E t v.
Lemma package_rename B V M Q A n E t v rho : rename_formula rho (package B V M Q A n E t v)=package (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Q) (rename_term rho A) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold package;rewrite ArithmeticRawReadbackPackage.package_rename,storage_rename,original_rename,normal_rename,raw_rename;reflexivity. Qed.
Definition at_read G B V M Q A n E t v R H T S J Z O N L x c
 (HM:derives G (ArithmeticJointReadbackInitialSetup.models B V M Q R H T S J Z O N L))
 (BR:derives G (Le R (ArithmeticJointReadbackOutputPackage.storage B V M Q)))
 (BT:derives G (Le T (ArithmeticJointReadbackOutputPackage.storage B V M Q)))
 (BO:derives G (Le O (ArithmeticJointReadbackOutputPackage.storage B V M Q)))
 (BX:derives G (Le x A))
 (HV:derives G (ArithmeticJointReadbackReplacementPackage.value B V M Q H R T S J Z O N L n E t v x))
 (HR:derives G (ArithmeticNormalizedFacts.fact T (Succ (normal B V M Q)) ArithmeticNormalizedProgram.ReadN [n;x;c;v])) :
 derives G (package B V M Q A n E t v).
Proof.
 pose proof (ArithmeticJointReadbackInitialSetup.ready G B V M Q R H T S J Z O N L HM) as HC.
 eapply (ArithmeticRawReadbackPackage.introduce G (storage B V M Q A)
 (original B V M Q) (normal B V M Q) (raw B V M Q) A n E t v R T O x c).
 - eapply transitive;[exact BR|apply models_bound].
 - eapply transitive;[exact BT|apply models_bound].
 - eapply transitive;[exact BO|apply models_bound].
 - apply output_bound.
 - apply certificate_bound.
 - apply and_intro;[exact (ArithmeticJointReadbackResources.original_model G (ArithmeticJointReadbackInitialSetup.parameters B V M Q H R T S J Z O N L) HC)|].
   apply and_intro;[exact (ArithmeticJointReadbackSetup.normal_model G (ArithmeticJointReadbackInitialSetup.parameters B V M Q H R T S J Z O N L) HC)|].
   apply and_intro;[exact (ArithmeticJointReadbackResources.raw_model G (ArithmeticJointReadbackInitialSetup.parameters B V M Q H R T S J Z O N L) HC)|].
   apply and_intro;[exact BX|apply and_intro;[eapply and_left;exact HV|]].
   apply and_intro;[eapply and_left;eapply and_right;exact HV|exact HR].
Defined.
Definition from_value G B V M Q A n E t v R H T S J Z O N L x
 (HM:derives G (ArithmeticJointReadbackInitialSetup.models B V M Q R H T S J Z O N L))
 (BR:derives G (Le R (ArithmeticJointReadbackOutputPackage.storage B V M Q)))
 (BT:derives G (Le T (ArithmeticJointReadbackOutputPackage.storage B V M Q)))
 (BO:derives G (Le O (ArithmeticJointReadbackOutputPackage.storage B V M Q)))
 (BX:derives G (Le x A))
 (HV:derives G (ArithmeticJointReadbackReplacementPackage.value B V M Q H R T S J Z O N L n E t v x))
 : derives G (package B V M Q A n E t v).
Proof.
 pose proof (ArithmeticReadbackWitness.joint G _ n x v _ (and_right _ _ _ (and_right _ _ _ HV))) as EX.
 change (derives G (ArithmeticReadbackWitness.witness (normal B V M Q) T n x v)) in EX.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticJointReadbackInitialSetup.models_rename in PHM.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite ?ArithmeticJointReadbackOutputPackage.storage_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;rewrite ?ArithmeticJointReadbackOutputPackage.storage_rename in PBT.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite ?ArithmeticJointReadbackOutputPackage.storage_rename in PBO.
 pose proof (renaming _ _ Datatypes.S BX) as PBX;cbn [rename_formula] in PBX;rewrite ?ArithmeticJointReadbackOutputPackage.storage_rename in PBX.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite ArithmeticJointReadbackReplacementPackage.value_rename in PHV.
 unfold ArithmeticReadbackWitness.witness in EX;eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply at_read;[relax PHM|relax PBR|relax PBT|relax PBO|relax PBX|relax PHV|].
 rewrite <- normal_rename;eapply and_right;apply here.
Defined.
Definition from_point G B V M Q A n E t v R H T S J Z O N L
 (BR:derives G (Le R (ArithmeticJointReadbackOutputPackage.storage B V M Q)))
 (BT:derives G (Le T (ArithmeticJointReadbackOutputPackage.storage B V M Q)))
 (BO:derives G (Le O (ArithmeticJointReadbackOutputPackage.storage B V M Q)))
 (HP:derives G (ArithmeticJointReadbackReplacementPackage.point B V M Q A n E t v R H T S J Z O N L)) :
 derives G (package B V M Q A n E t v).
Proof.
 pose proof (and_left _ _ _ HP) as HM.
 pose proof (and_right _ _ _ HP) as EX.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticJointReadbackInitialSetup.models_rename in PHM.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite ArithmeticJointReadbackOutputPackage.storage_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;rewrite ArithmeticJointReadbackOutputPackage.storage_rename in PBT.
 pose proof (renaming _ _ Datatypes.S BO) as PBO;cbn [rename_formula] in PBO;rewrite ArithmeticJointReadbackOutputPackage.storage_rename in PBO.
 unfold ArithmeticJointReadbackReplacementPackage.certificate in EX;eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply from_value;[relax PHM|relax PBR|relax PBT|relax PBO|eapply and_left;apply here|eapply and_right;apply here].
Defined.
Definition construct G B V M Q A n E t v
 (HP:derives G (ArithmeticJointReadbackReplacementPackage.package B V M Q A n E t v)) :
 derives G (package B V M Q A n E t v).
Proof.
 unfold ArithmeticJointReadbackReplacementPackage.package in HP;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold ArithmeticQuantifierBlocks.raise;rewrite package_rename.
 eapply (from_point _ (up 9 B) (up 9 V) (up 9 M) (up 9 Q) (up 9 A) (up 9 n) (up 9 E) (up 9 t) (up 9 v)
 (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[| | |apply here].
 - pose proof (ArithmeticClauseAssignments.variable_bound 9 (ArithmeticJointReadbackOutputPackage.storage B V M Q) G 8 ltac:(lia)) as HB;
   unfold up in HB;rewrite ArithmeticJointReadbackOutputPackage.storage_rename in HB;apply under;exact HB.
 - pose proof (ArithmeticClauseAssignments.variable_bound 9 (ArithmeticJointReadbackOutputPackage.storage B V M Q) G 6 ltac:(lia)) as HB;
   unfold up in HB;rewrite ArithmeticJointReadbackOutputPackage.storage_rename in HB;apply under;exact HB.
 - pose proof (ArithmeticClauseAssignments.variable_bound 9 (ArithmeticJointReadbackOutputPackage.storage B V M Q) G 2 ltac:(lia)) as HB;
   unfold up in HB;rewrite ArithmeticJointReadbackOutputPackage.storage_rename in HB;apply under;exact HB.
Defined.
End ArithmeticJointReadbackExport.
Print Assumptions ArithmeticJointReadbackExport.construct.
