(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup ArithmeticReplacementCodeSetup ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticRawReplacementProgram ArithmeticWeakTargetNodesSyntax ArithmeticTermNodesBounds ArithmeticUniformRawReplacement ArithmeticRecoveredRawWeak ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree ArithmeticReadbackSupportAssembly ArithmeticReadbackMassResources ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesProgram ArithmeticReadbackRecursionFuel.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackSetup ArithmeticNaturalTotality ArithmeticReadbackFunctionSyntax ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackData ArithmeticStrongInduction.
Module ArithmeticJointReadbackSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup.
Import ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree.
Import ArithmeticJointReadbackData.ArithmeticJointReadbackData.
Definition range P:=Add (normal_bound P) (Add (map_bound P) (Add (work_bound P)
 (Add (source_bound P) (Add (mass_resource P) (Add (mass_limit (mass_resource P)) (Add (count_log P) (code_log P))))))).
Lemma range_rename P rho : rename_term rho (range P)=range (rename_parameters rho P).
Proof. reflexivity. Qed.
Lemma range_subst P rho : subst_term rho (range P)=range (subst_parameters rho P).
Proof. reflexivity. Qed.
Definition replace_point P normal p r n k E F t c N x v w l s a e:=Imp (Le (bound l w s) p) (Imp (replacement P normal r n k E F t c N x v w l s a e) (result P n x v (bound l w s))).
Lemma replace_point_bounded P normal p r n k E F t c N x v w l s a e : bounded (replace_point P normal p r n k E F t c N x v w l s a e).
Proof. apply bounded_imp;[constructor|apply bounded_imp;[apply replacement_bounded|apply result_bounded]]. Qed.
Lemma replace_point_rename P normal p r n k E F t c N x v w l s a e rho : rename_formula rho (replace_point P normal p r n k E F t c N x v w l s a e)=replace_point (rename_parameters rho P) normal (rename_term rho p) (rename_term rho r) (rename_term rho n) (rename_term rho k) (rename_term rho E) (rename_term rho F) (rename_term rho t) (rename_term rho c) (rename_term rho N) (rename_term rho x) (rename_term rho v) (rename_term rho w) (rename_term rho l) (rename_term rho s) (rename_term rho a) (rename_term rho e).
Proof. unfold replace_point;cbn [rename_formula];rewrite bound_rename,replacement_rename,result_rename;reflexivity. Qed.
Lemma replace_point_subst P normal p r n k E F t c N x v w l s a e rho : subst_formula rho (replace_point P normal p r n k E F t c N x v w l s a e)=replace_point (subst_parameters rho P) normal (subst_term rho p) (subst_term rho r) (subst_term rho n) (subst_term rho k) (subst_term rho E) (subst_term rho F) (subst_term rho t) (subst_term rho c) (subst_term rho N) (subst_term rho x) (subst_term rho v) (subst_term rho w) (subst_term rho l) (subst_term rho s) (subst_term rho a) (subst_term rho e).
Proof. unfold replace_point;cbn [subst_formula];rewrite bound_subst,replacement_subst,result_subst;reflexivity. Qed.
Definition replace_at P normal p:=alls 15 (range P) (replace_point (up_parameters 15 P) normal (up 15 p) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma replace_at_bounded P normal p : bounded (replace_at P normal p).
Proof. apply alls_bounded,replace_point_bounded. Qed.
Lemma replace_at_rename P normal p rho : rename_formula rho (replace_at P normal p)=replace_at (rename_parameters rho P) normal (rename_term rho p).
Proof. unfold replace_at;rewrite all_block_rename,range_rename,replace_point_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma replace_at_subst P normal p rho : subst_formula rho (replace_at P normal p)=replace_at (subst_parameters rho P) normal (subst_term rho p).
Proof. unfold replace_at;rewrite ArithmeticUniversalBlocks.block_subst,range_subst,replace_point_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Definition use_replace G P normal p r n k E F t c N x v w l s a e
 (HB:forall i,i<15->derives G (Le (nth i [e;a;s;l;w;v;x;N;c;t;F;E;k;n;r] Zero) (range P)))
 (HA:derives G (replace_at P normal p))
 (HP:derives G (Le (bound l w s) p)) (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (result P n x v (bound l w s)).
Proof.
 pose proof (assigned 15 G (range P) _ (fun i=>nth i [e;a;s;l;w;v;x;N;c;t;F;E;k;n;r] Zero) HB HA) as H;
 rewrite replace_point_subst,parameters_assign,!assign_up in H;cbn [subst_term assign nth] in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HP) HI).
Defined.
Definition apply_point P p r n f c F u d U v w l s q a e:=Imp (Le (bound l w s) p) (Imp (application P r n f c F u d U v w l s q a e) (result P n (binary TApp f u) v (bound l w s))).
Lemma apply_point_bounded P p r n f c F u d U v w l s q a e : bounded (apply_point P p r n f c F u d U v w l s q a e).
Proof. apply bounded_imp;[constructor|apply bounded_imp;[apply application_bounded|apply result_bounded]]. Qed.
Lemma apply_point_rename P p r n f c F u d U v w l s q a e rho : rename_formula rho (apply_point P p r n f c F u d U v w l s q a e)=apply_point (rename_parameters rho P) (rename_term rho p) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho c) (rename_term rho F) (rename_term rho u) (rename_term rho d) (rename_term rho U) (rename_term rho v) (rename_term rho w) (rename_term rho l) (rename_term rho s) (rename_term rho q) (rename_term rho a) (rename_term rho e).
Proof. unfold apply_point;cbn [rename_formula];rewrite bound_rename,application_rename,result_rename;reflexivity. Qed.
Lemma apply_point_subst P p r n f c F u d U v w l s q a e rho : subst_formula rho (apply_point P p r n f c F u d U v w l s q a e)=apply_point (subst_parameters rho P) (subst_term rho p) (subst_term rho r) (subst_term rho n) (subst_term rho f) (subst_term rho c) (subst_term rho F) (subst_term rho u) (subst_term rho d) (subst_term rho U) (subst_term rho v) (subst_term rho w) (subst_term rho l) (subst_term rho s) (subst_term rho q) (subst_term rho a) (subst_term rho e).
Proof. unfold apply_point;cbn [subst_formula];rewrite bound_subst,application_subst,result_subst;reflexivity. Qed.
Definition apply_at P p:=alls 15 (range P) (apply_point (up_parameters 15 P) (up 15 p) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma apply_at_bounded P p : bounded (apply_at P p).
Proof. apply alls_bounded,apply_point_bounded. Qed.
Lemma apply_at_rename P p rho : rename_formula rho (apply_at P p)=apply_at (rename_parameters rho P) (rename_term rho p).
Proof. unfold apply_at;rewrite all_block_rename,range_rename,apply_point_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma apply_at_subst P p rho : subst_formula rho (apply_at P p)=apply_at (subst_parameters rho P) (subst_term rho p).
Proof. unfold apply_at;rewrite ArithmeticUniversalBlocks.block_subst,range_subst,apply_point_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Definition use_apply G P p r n f c F u d U v w l s q a e
 (HB:forall i,i<15->derives G (Le (nth i [e;a;q;s;l;w;v;U;d;u;F;c;f;n;r] Zero) (range P)))
 (HA:derives G (apply_at P p))
 (HP:derives G (Le (bound l w s) p)) (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (result P n (binary TApp f u) v (bound l w s)).
Proof.
 pose proof (assigned 15 G (range P) _ (fun i=>nth i [e;a;q;s;l;w;v;U;d;u;F;c;f;n;r] Zero) HB HA) as H;
 rewrite apply_point_subst,parameters_assign,!assign_up in H;cbn [subst_term assign nth] in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HP) HI).
Defined.
Definition joint P p:=And (replace_at P true p) (And (replace_at P false p) (apply_at P p)).
Definition property P:=joint (rename_parameters Datatypes.S P) (Var 0).
Lemma joint_bounded P p : bounded (joint P p).
Proof. apply bounded_and;[apply replace_at_bounded|apply bounded_and;[apply replace_at_bounded|apply apply_at_bounded]]. Qed.
Lemma joint_rename P p rho : rename_formula rho (joint P p)=joint (rename_parameters rho P) (rename_term rho p).
Proof. unfold joint;cbn [rename_formula];rewrite !replace_at_rename,apply_at_rename;reflexivity. Qed.
Lemma joint_subst P p rho : subst_formula rho (joint P p)=joint (subst_parameters rho P) (subst_term rho p).
Proof. unfold joint;cbn [subst_formula];rewrite !replace_at_subst,apply_at_subst;reflexivity. Qed.
Lemma property_inst P p : inst p (property P)=joint P p.
Proof. unfold property,inst;rewrite joint_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P rho : rename_formula (lift_rename rho) (property P)=property (rename_parameters rho P).
Proof. unfold property;rewrite joint_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
End ArithmeticJointReadbackSyntax.
