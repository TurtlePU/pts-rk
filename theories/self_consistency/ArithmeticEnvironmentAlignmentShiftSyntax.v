(** Bounded source-code invariant for alignment under actual shifts.
    The insertion position stays fixed and the value-renaming cutoff increases. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup.
Module ArithmeticEnvironmentAlignmentShiftSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup.ArithmeticEnvironmentAlignmentSetup.
Definition point P E j k F X Z:=Imp (Le (Succ k) (worker_bound P))
 (Imp (aligned P j k E F) (Imp (envshift P E X) (Imp (envshift P F Z) (aligned P j (Succ k) X Z)))).
Definition at_code P E:=alls 5 (worker_bound P) (point (up_parameters 5 P) (up 5 E) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P E j k F X Z : bounded (point P E j k F X Z).
Proof. unfold point;repeat apply bounded_imp;try apply fact_bounded;constructor. Qed.
Lemma at_bounded P E : bounded (at_code P E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P E j k F X Z f : rename_formula f (point P E j k F X Z)=
 point (rename_parameters f P) (rename_term f E) (rename_term f j) (rename_term f k) (rename_term f F) (rename_term f X) (rename_term f Z).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !aligned_rename,!envshift_rename;reflexivity. Qed.
Lemma point_subst P E j k F X Z s : subst_formula s (point P E j k F X Z)=
 point (subst_parameters s P) (subst_term s E) (subst_term s j) (subst_term s k) (subst_term s F) (subst_term s X) (subst_term s Z).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !aligned_subst,!envshift_subst;reflexivity. Qed.
Lemma at_rename P E f : rename_formula f (at_code P E)=at_code (rename_parameters f P) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P E s : subst_formula s (at_code P E)=at_code (subst_parameters s P) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P E : inst E (property P)=at_code P E.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P E a (HP:derives G (before (property P) E)) (HA:derives G (Le (Succ a) E)) : derives G (at_code P a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P E j k F X Z (HP:derives G (at_code P E))
 (BJ:derives G (Le j (worker_bound P))) (HK:derives G (Le (Succ k) (worker_bound P)))
 (HI:derives G (aligned P j k E F)) (HX:derives G (envshift P E X)) (HZ:derives G (envshift P F Z)) : derives G (aligned P j (Succ k) X Z).
Proof.
 pose (a:=fun z=>match z with 0=>Z|1=>X|2=>F|3=>k|_=>j end).
 assert (HA:forall z,z<5->derives G (Le (a z) (worker_bound P))).
 { intros [|[|[|[|[|z]]]]] Hz;try lia;unfold a.
  - exact (env_field G P F Z 1 HZ).
  - exact (env_field G P E X 1 HX).
  - exact (env_field G P F Z 0 HZ).
  - apply ArithmeticCallBounds.ArithmeticCallBounds.forget_successor;exact HK.
  - exact BJ. }
 pose proof (assigned 5 G (worker_bound P) _ a HA HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HK) HI) HX) HZ).
Defined.
End ArithmeticEnvironmentAlignmentShiftSyntax.
Print Assumptions ArithmeticEnvironmentAlignmentShiftSyntax.use_at.
