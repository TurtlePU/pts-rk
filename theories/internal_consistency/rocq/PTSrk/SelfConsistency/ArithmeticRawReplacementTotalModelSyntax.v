(** The three fresh model witnesses fit one explicit finite code bound. The package states the literal model conditions, with no replacement-totality premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds ArithmeticFiniteSetActions ArithmeticWitnessAssignments.
Module ArithmeticRawReplacementTotalModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition instance Q H S T:=RawReplacementTotalParameters Q H S T.
Definition lookup_size Q:=lookup_bound (instance Q Zero Zero Zero).
Definition size Q:=bound (instance Q Zero Zero Zero).
Definition cap Q:=capacity (Succ (size Q)).
Lemma instance_rename Q H S T f : rename_parameters f (instance Q H S T)=instance (ArithmeticIteratedEnvironmentSetup.rename_parameters f Q) (rename_term f H) (rename_term f S) (rename_term f T).
Proof. reflexivity. Qed.
Lemma instance_subst Q H S T f : subst_parameters f (instance Q H S T)=instance (ArithmeticIteratedEnvironmentSetup.subst_parameters f Q) (subst_term f H) (subst_term f S) (subst_term f T).
Proof. reflexivity. Qed.
Lemma lookup_size_rename Q f : rename_term f (lookup_size Q)=lookup_size (ArithmeticIteratedEnvironmentSetup.rename_parameters f Q).
Proof. unfold lookup_size;rewrite lookup_bound_rename,instance_rename;reflexivity. Qed.
Lemma lookup_size_subst Q f : subst_term f (lookup_size Q)=lookup_size (ArithmeticIteratedEnvironmentSetup.subst_parameters f Q).
Proof. unfold lookup_size;rewrite lookup_bound_subst,instance_subst;reflexivity. Qed.
Lemma size_rename Q f : rename_term f (size Q)=size (ArithmeticIteratedEnvironmentSetup.rename_parameters f Q).
Proof. unfold size;rewrite bound_rename,instance_rename;reflexivity. Qed.
Lemma size_subst Q f : subst_term f (size Q)=size (ArithmeticIteratedEnvironmentSetup.subst_parameters f Q).
Proof. unfold size;rewrite bound_subst,instance_subst;reflexivity. Qed.
Lemma cap_rename Q f : rename_term f (cap Q)=cap (ArithmeticIteratedEnvironmentSetup.rename_parameters f Q).
Proof. unfold cap,capacity;cbn [rename_term];rewrite size_rename;reflexivity. Qed.
Lemma cap_subst Q f : subst_term f (cap Q)=cap (ArithmeticIteratedEnvironmentSetup.subst_parameters f Q).
Proof. unfold cap,capacity;cbn [subst_term];rewrite size_subst;reflexivity. Qed.
Definition point Q H S T:=conditions (instance Q H S T).
Definition package Q:=exists_block 3 (cap Q)
 (point (ArithmeticIteratedEnvironmentSetup.up_parameters 3 Q) (Var 2) (Var 1) (Var 0)).
Lemma point_rename Q H S T f : rename_formula f (point Q H S T)=point (ArithmeticIteratedEnvironmentSetup.rename_parameters f Q) (rename_term f H) (rename_term f S) (rename_term f T).
Proof. unfold point;rewrite conditions_rename,instance_rename;reflexivity. Qed.
Lemma point_subst Q H S T f : subst_formula f (point Q H S T)=point (ArithmeticIteratedEnvironmentSetup.subst_parameters f Q) (subst_term f H) (subst_term f S) (subst_term f T).
Proof. unfold point;rewrite conditions_subst,instance_subst;reflexivity. Qed.
Lemma package_rename Q f : rename_formula f (package Q)=package (ArithmeticIteratedEnvironmentSetup.rename_parameters f Q).
Proof. unfold package;rewrite block_rename,point_rename,ArithmeticIteratedEnvironmentSetup.up_parameters_rename,cap_rename;reflexivity. Qed.
Definition introduce G Q H S T (BH:derives G (Le H (cap Q))) (BS:derives G (Le S (cap Q))) (BT:derives G (Le T (cap Q)))
 (HP:derives G (point Q H S T)) : derives G (package Q).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun z=>match z with 0=>T|1=>S|_=>H end)).
 - intros [|[|[|z]]] Hz;try lia;assumption.
 - rewrite point_subst,ArithmeticIteratedEnvironmentSetup.parameters_assign;exact HP.
Defined.
Definition lookup_capacity G Q : derives G (Le (capacity (Succ (lookup_size Q))) (cap Q)).
Proof. apply ArithmeticIteratedEnvironmentBounds.capacity_monotone;apply extend_right. Defined.

End ArithmeticRawReplacementTotalModelSyntax.
