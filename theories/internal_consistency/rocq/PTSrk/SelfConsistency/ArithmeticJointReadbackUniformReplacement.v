(** Data-only capacities and literal premises for uniform replacement
    readback. The small source worker carrier remains independent. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier
 ArithmeticRelativeModelCarrier ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackCarrier ArithmeticReadbackFunctionSyntax
 ArithmeticUniformRawReplacement ArithmeticRawReadbackInput ArithmeticJointReadbackSetup ArithmeticJointReadbackData
 ArithmeticJointReadbackResources ArithmeticJointReadbackInitialSetup ArithmeticJointReadbackInputTransfer
 ArithmeticJointReadbackInitialReplacement ArithmeticJointReadbackInitialApplication ArithmeticJointReadbackReplacementPackage.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedRawTransfer ArithmeticJointReadbackOutputPackage
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments
 ArithmeticJointReadbackReplacementInput.
Module ArithmeticJointReadbackUniformReplacement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup ArithmeticJointReadbackResources.ArithmeticJointReadbackResources
 ArithmeticJointReadbackReplacementInput.ArithmeticJointReadbackReplacementInput
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition result B V M Y D n E t v:=ArithmeticJointReadbackReplacementPackage.package (base B V Y) V M (seed V Y D) (output_bound V Y) n E t v.
Lemma result_rename B V M Y D n E t v rho : rename_formula rho (result B V M Y D n E t v)=result (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold result;rewrite ArithmeticJointReadbackReplacementPackage.package_rename,base_rename,seed_rename,output_bound_rename;reflexivity. Qed.
Definition with_pair G B V M Y D R0 T0 S0 A0 I0 normal r n k E F t c Tn v d H R T S J Z O N L I
 (HI:derives G (input B V M Y D R0 T0 S0 A0 I0 normal r n k E F t c Tn v d))
 (HM:derives G (models B V M Y D H R T S J Z O N L))
 (MI:derives G (ArithmeticEnvironmentReadbackProgram.model D T (Succ (normal_bound (settings B V M Y D H R T S J Z O N L))) I (Succ D))) :
 derives G (certificate B V M Y D H R T S J Z O N L n E t v).
Proof.
 pose proof (ready G B V M Y D H R T S J Z O N L HM) as HC.
 pose proof (ArithmeticRawReadbackInput.construct G B V Y R0 T0 A0 normal n k E t c Tn (and_left _ _ _ HI)) as HP.
 pose proof (ArithmeticBoundedRawTransfer.from_package G (Add V Y) (syntax_bound (settings B V M Y D H R T S J Z O N L)) R (map_bound (settings B V M Y D H R T S J Z O N L)) O n k E t HP
  (original_model G _ HC) (raw_model G _ HC)
  (raw_original_cover G B V M Y D H R T S J Z O N L) (raw_map_cover G B V M Y D H R T S J Z O N L HM)) as HRaw.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite input_rename in PI.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S MI) as PJ;rewrite ArithmeticEnvironmentReadbackProgram.model_rename in PJ;cbn [rename_term] in PJ;rewrite normal_bound_rename in PJ.
 unfold ArithmeticBoundedRawTransfer.certificate in HRaw.
 eapply ex_elim;[exact HRaw|].
 unfold shift_formula;rewrite certificate_rename.
 eapply from_value;[relax PI|relax PM|relax PJ| | |].
 - rewrite <-output_bound_rename;eapply and_left;apply here.
 - unfold ArithmeticJointReadbackData.raw;rewrite <-map_bound_rename;eapply and_left;eapply and_right;apply here.
 - unfold ArithmeticJointReadbackData.scope;rewrite <-syntax_bound_rename;eapply and_right;eapply and_right;apply here.
Defined.
Definition after_models G B V M Y D R0 T0 S0 A0 I0 normal r n k E F t c Tn v d H R T S J Z O N L
 (HI:derives G (input B V M Y D R0 T0 S0 A0 I0 normal r n k E F t c Tn v d)) (HM:derives G (models B V M Y D H R T S J Z O N L)) : derives G (certificate B V M Y D H R T S J Z O N L n E t v).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite input_rename in PI.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 eapply ex_elim;[exact (ArithmeticEnvironmentReadbackProgram.exists_model G D T (Succ (normal_bound (settings B V M Y D H R T S J Z O N L))) (Succ D))|].
 unfold shift_formula;rewrite certificate_rename.
 eapply with_pair;[relax PI|relax PM|].
 rewrite <-normal_bound_rename;eapply and_right;apply here.
Defined.
Definition construct G B V M Y D R0 T0 S0 A0 I0 normal r n k E F t c Tn v d (HI:derives G (input B V M Y D R0 T0 S0 A0 I0 normal r n k E F t c Tn v d)) : derives G (result B V M Y D n E t v).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticJointReadbackOutputPackage.storage (base B V Y) V M (seed V Y D)) G _ HI) as PI;
 unfold ArithmeticQuantifierBlocks.raise in PI;rewrite input_rename in PI.
 pose proof (ArithmeticJointReadbackOutputPackage.construct_models G (base B V Y) V M (seed V Y D)) as HM.
 unfold ArithmeticJointReadbackOutputPackage.model_package in HM.
 unfold up in HM;rewrite base_rename,seed_rename in HM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HM].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename.
 eapply (ArithmeticJointReadbackReplacementPackage.introduce _ _ _ _ _ _ _ _ _ _
 (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - intros i Hi.
   rewrite <-base_rename,<-seed_rename,<-ArithmeticJointReadbackOutputPackage.storage_rename.
   destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];cbn [nth];try lia;
   apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - apply here.
 - eapply after_models;[relax PI|apply here].
Defined.
Definition sentence normal:=ArithmeticQuantifierBlocks.alls 20 (Imp (input (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) normal (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)) (result (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 8) (Var 6) (Var 4) (Var 1))).
Definition universal normal : derives [] (sentence normal).
Proof. unfold sentence;do 20 apply all_intro;apply imp_intro;eapply construct;apply here. Defined.
End ArithmeticJointReadbackUniformReplacement.
Print Assumptions ArithmeticJointReadbackUniformReplacement.construct.
Print Assumptions ArithmeticJointReadbackUniformReplacement.universal.
