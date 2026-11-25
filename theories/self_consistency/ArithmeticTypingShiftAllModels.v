(** Construct all eleven typing-shift models from a numerical seed.
    The two source tables and nine auxiliary tables share one storage bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence ArithmeticTypingShiftModelLimits ArithmeticTypingShiftModelSyntax ArithmeticTypingShiftModelConstruction ArithmeticIteratedEnvironmentBounds ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticReadbackScopeBounds.
Module ArithmeticTypingShiftAllModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Definition storage B:=capacity (Succ (ArithmeticTypingShiftModelLimits.model_limit B)).
Lemma storage_rename B f : rename_term f (storage B)=storage (rename_term f B).
Proof. unfold storage,capacity;cbn [rename_term];rewrite ArithmeticTypingShiftModelLimits.model_limit_rename;reflexivity. Qed.
Lemma storage_subst B f : subst_term f (storage B)=storage (subst_term f B).
Proof. unfold storage,capacity;cbn [subst_term];rewrite ArithmeticTypingShiftModelLimits.model_limit_subst;reflexivity. Qed.
Definition package B:=exists_block 2 (storage B)
 (ArithmeticTypingShiftModelSyntax.package (up 2 B) (Var 1) (Var 0)).
Lemma package_bounded B : bounded (package B).
Proof. apply exists_bounded,ArithmeticTypingShiftModelSyntax.package_bounded. Qed.
Lemma package_rename B f : rename_formula f (package B)=package (rename_term f B).
Proof. unfold package;rewrite block_rename,ArithmeticTypingShiftModelSyntax.package_rename,storage_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma package_subst B f : subst_formula f (package B)=package (subst_term f B).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,ArithmeticTypingShiftModelSyntax.package_subst,storage_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition seed_cover G B : derives G (Le B (ArithmeticTypingShiftModelLimits.model_limit B)).
Proof. eapply transitive with (t:=ArithmeticTypingShiftModelLimits.scope_limit B);apply extend_right. Defined.
Definition source_storage G B : derives G (Le (capacity (Succ B)) (storage B)).
Proof. apply ArithmeticIteratedEnvironmentBounds.capacity_monotone,seed_cover. Defined.
Definition after_2 G B R T
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (BR:derives G (Le R (capacity (Succ B))))
 (MT:derives G (ArithmeticNormalizedFacts.model B R (Succ B) T (Succ B)))
 (BT:derives G (Le T (capacity (Succ B)))) : derives G (package B).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>T|_=>R end)).
 - intros [|[|z]] Hz;try lia; (eapply transitive;[eassumption|apply source_storage]).
 - rewrite ArithmeticTypingShiftModelSyntax.package_subst,assign_up;cbn [subst_term].
   apply ArithmeticTypingShiftModelConstruction.construct;assumption.
Defined.
Definition after_1 G B R
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (BR:derives G (Le R (capacity (Succ B)))) : derives G (package B).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G B R (Succ B) (Succ B)) as HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_2 _ (shift_term B) (shift_term R) (Var 0));
 [relax PMR|relax PBR|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition construct G B : derives G (package B).
Proof.
 pose proof (ArithmeticOriginalModelExistence.exists_model G B (Succ B)) as HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_1 _ (shift_term B) (Var 0));[eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition universal : derives [] (All (package (Var 0))).
Proof. apply all_intro,construct. Defined.
End ArithmeticTypingShiftAllModels.
Print Assumptions ArithmeticTypingShiftAllModels.construct.
Print Assumptions ArithmeticTypingShiftAllModels.universal.
