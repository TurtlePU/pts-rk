(** Uniform EA application readback: construct all fixed models and
    certificate witnesses from literal input ReadN and Apply facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticWorkerWorkProgram
 ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData ArithmeticJointReadbackInitialSetup
 ArithmeticJointReadbackInitialApplication ArithmeticJointReadbackOutputPackage.
Module ArithmeticJointReadbackUniformApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticJointReadbackInitialSetup.ArithmeticJointReadbackInitialSetup.
Definition seed V f u:=Add V (binary TApp f u).
Definition input B V M R0 T0 S0 r n f c F u d U v:=And
 (ArithmeticCheckerFacts.model B R0 (Succ B)) (And
 (ArithmeticNormalizedFacts.model V R0 (Succ B) T0 (Succ V)) (And
 (ArithmeticHereditaryFacts.model M R0 (Succ B) S0 (Succ M)) (And
 (ArithmeticNormalizedFacts.fact T0 (Succ V) ArithmeticNormalizedProgram.ReadN [n;f;c;F]) (And
 (ArithmeticNormalizedFacts.fact T0 (Succ V) ArithmeticNormalizedProgram.ReadN [n;u;d;U])
 (ArithmeticHereditaryFacts.fact S0 (Succ M) ArithmeticHereditaryProgram.Apply [r;n;F;U;v]))))).
Definition result B V M n f u v:=ArithmeticJointReadbackOutputPackage.package B V M (seed V f u) n (binary TApp f u) v.
Lemma seed_rename V f u rho : rename_term rho (seed V f u)=seed (rename_term rho V) (rename_term rho f) (rename_term rho u).
Proof. unfold seed;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma input_rename B V M R0 T0 S0 r n f c F u d U v rho : rename_formula rho (input B V M R0 T0 S0 r n f c F u d U v)=input (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho R0) (rename_term rho T0) (rename_term rho S0) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho c) (rename_term rho F) (rename_term rho u) (rename_term rho d) (rename_term rho U) (rename_term rho v).
Proof. unfold input;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticHereditaryFacts.model_rename,!ArithmeticNormalizedFacts.fact_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma result_rename B V M n f u v rho : rename_formula rho (result B V M n f u v)=result (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho n) (rename_term rho f) (rename_term rho u) (rename_term rho v).
Proof. unfold result;rewrite ArithmeticJointReadbackOutputPackage.package_rename,seed_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition value G B V M R0 T0 S0 r n f c F u d U v R H T S J Z O N L
 (HI:derives G (input B V M R0 T0 S0 r n f c F u d U v))
 (HM:derives G (models B V M (seed V f u) R H T S J Z O N L)) :
 derives G (ArithmeticJointReadbackInitialApplication.output B V M (seed V f u) H R T S J Z O N L n (binary TApp f u) v).
Proof.
 pose proof (and_left _ _ _ HI) as MR.
 pose proof (and_left _ _ _ (and_right _ _ _ HI)) as MT.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HI))) as MS.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HI)))) as RF.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HI))))) as RU.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HI))))) as HS.
 pose proof (ready G B V M (seed V f u) R H T S J Z O N L HM) as HC.
 eapply ArithmeticJointReadbackInitialApplication.apply.
 - exact HC.
 - exact (normalized_fact G B V M (seed V f u) H R T S J Z O N L R0 T0 ArithmeticNormalizedProgram.ReadN [n;f;c;F] HC MR MT RF).
 - exact (normalized_fact G B V M (seed V f u) H R T S J Z O N L R0 T0 ArithmeticNormalizedProgram.ReadN [n;u;d;U] HC MR MT RU).
 - exact (source_fact G B V M (seed V f u) H R T S J Z O N L R0 S0 ArithmeticHereditaryProgram.Apply [r;n;F;U;v] HC MR MS HS).
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G T0 (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;f;c;F] 2 RF)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G T0 (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;d;U] 2 RU)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G T0 (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;f;c;F] 0 RF)|apply ArithmeticAdditionCancellation.extend_right].
 - apply ArithmeticDigitBounds.extend_left.
Defined.
Definition construct G B V M R0 T0 S0 r n f c F u d U v
 (HI:derives G (input B V M R0 T0 S0 r n f c F u d U v)) :
 derives G (result B V M n f u v).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticJointReadbackOutputPackage.storage B V M (seed V f u)) G _ HI) as PI;
 unfold ArithmeticQuantifierBlocks.raise in PI;rewrite input_rename in PI.
 pose proof (ArithmeticJointReadbackOutputPackage.construct_models G B V M (seed V f u)) as HM.
 unfold ArithmeticJointReadbackOutputPackage.model_package in HM.
 unfold up in HM;rewrite seed_rename in HM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HM].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename.
 eapply (ArithmeticJointReadbackOutputPackage.introduce _ _ _ _ _ _ _ _
 (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - intros i Hi.
   rewrite <-seed_rename,<-ArithmeticJointReadbackOutputPackage.storage_rename.
   destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];cbn [nth];try lia;
   apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - apply here.
 - eapply value;[relax PI|apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 15 (Imp (input (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)) (result (Var 14) (Var 13) (Var 12) (Var 7) (Var 6) (Var 3) (Var 0))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 15 apply all_intro;apply imp_intro;eapply construct;apply here. Defined.
End ArithmeticJointReadbackUniformApplication.
Print Assumptions ArithmeticJointReadbackUniformApplication.construct.
Print Assumptions ArithmeticJointReadbackUniformApplication.universal.
