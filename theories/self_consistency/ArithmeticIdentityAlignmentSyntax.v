(** Bounded cutoff-induction invariant for alignment of actual identities. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup.
Module ArithmeticIdentityAlignmentSyntax.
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
Definition identity P n E:=fact (worker_table P) (Succ (worker_bound P)) (slot Identity) [n;E].
Lemma identity_rename P n E f : rename_formula f (identity P n E)=identity (rename_parameters f P) (rename_term f n) (rename_term f E).
Proof. unfold identity;rewrite fact_rename;reflexivity. Qed.
Lemma identity_subst P n E s : subst_formula s (identity P n E)=identity (subst_parameters s P) (subst_term s n) (subst_term s E).
Proof. unfold identity;rewrite fact_subst;reflexivity. Qed.
Definition zero_guard P:=Le (invoke Natural [Zero;Zero]) (completion_bound P).
Lemma zero_guard_rename P f : rename_formula f (zero_guard P)=zero_guard (rename_parameters f P).
Proof. unfold zero_guard;cbn [rename_formula];rewrite ArithmeticCallSyntax.ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition point P k n E F:=Imp (Le k n) (Imp (identity P n E) (Imp (identity P (Succ n) F) (aligned P k k E F))).
Definition at_code P k:=alls 3 (worker_bound P) (point (up_parameters 3 P) (up 3 k) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P k n E F : bounded (point P k n E F).
Proof. unfold point;repeat apply bounded_imp;try apply fact_bounded;constructor. Qed.
Lemma at_bounded P k : bounded (at_code P k).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P k n E F f : rename_formula f (point P k n E F)=point (rename_parameters f P) (rename_term f k) (rename_term f n) (rename_term f E) (rename_term f F).
Proof. unfold point;cbn [rename_formula];rewrite !identity_rename,aligned_rename;reflexivity. Qed.
Lemma point_subst P k n E F s : subst_formula s (point P k n E F)=point (subst_parameters s P) (subst_term s k) (subst_term s n) (subst_term s E) (subst_term s F).
Proof. unfold point;cbn [subst_formula];rewrite !identity_subst,aligned_subst;reflexivity. Qed.
Lemma at_rename P k f : rename_formula f (at_code P k)=at_code (rename_parameters f P) (rename_term f k).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P k s : subst_formula s (at_code P k)=at_code (subst_parameters s P) (subst_term s k).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P k : inst k (property P)=at_code P k.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma parameters_next P : subst_parameters next_subst (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply next_shift. Qed.
Lemma property_next P : subst_formula next_subst (property P)=at_code (rename_parameters Datatypes.S P) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst,parameters_next;reflexivity. Qed.
Definition identity_field G P n E j (H:derives G (identity P n E)) : derives G (Le (nth j [n;E] Zero) (worker_bound P)).
Proof. apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (slot Identity) [n;E] j H). Defined.
Definition use_at G P k n E F (HP:derives G (at_code P k)) (HK:derives G (Le k n))
 (HE:derives G (identity P n E)) (HF:derives G (identity P (Succ n) F)) : derives G (aligned P k k E F).
Proof.
 pose (a:=fun z=>match z with 0=>F|1=>E|_=>n end).
 assert (HA:forall z,z<3->derives G (Le (a z) (worker_bound P))).
 { intros [|[|[|z]]] Hz;try lia;unfold a;[exact (identity_field G P (Succ n) F 1 HF)|exact (identity_field G P n E 1 HE)|exact (identity_field G P n E 0 HE)]. }
 pose proof (assigned 3 G (worker_bound P) _ a HA HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HK) HE) HF).
Defined.
End ArithmeticIdentityAlignmentSyntax.
Print Assumptions ArithmeticIdentityAlignmentSyntax.use_at.
