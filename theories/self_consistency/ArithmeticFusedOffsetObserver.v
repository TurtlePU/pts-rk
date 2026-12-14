(** Complete the exact output tables of a typing-offset construction to
    a hereditary observer. This permits a recursive declaration typing to
    be used literally by the next binder, as well as by the final result. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticFiniteSetActions ArithmeticCallSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryFacts ArithmeticEnvironmentInvariantProgram ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentShiftSyntax
 ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.
Module ArithmeticFusedOffsetObserver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition entry:=ArithmeticTypedModelSyntax.entry_limit Zero.
Definition worker_cap:=capacity (Succ Zero).
Definition entry_cap:=capacity (Succ entry).
Definition cap:=Add worker_cap entry_cap.
Definition floor:=Add (ArithmeticTypedModelSyntax.syntax_limit Zero) (ArithmeticTypedModelSyntax.normal_limit Zero).
Definition observer P U I:=HereditaryNormalParameters (ArithmeticTypingOffsetParameters.out_bound P)
 (ArithmeticTypingOffsetParameters.out_aux_bound P) Zero entry (ArithmeticTypingOffsetParameters.out_original P)
 (ArithmeticTypingOffsetParameters.out_aux P) U I.
Definition package P:=exists_block 2 cap (conditions (observer (ArithmeticTypingOffsetParameters.up_parameters 2 P) (Var 1) (Var 0))).
Lemma observer_rename P U I f:rename_parameters f (observer P U I)=observer (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_term f U) (rename_term f I).
Proof. reflexivity. Qed.
Lemma observer_subst P U I f:subst_parameters f (observer P U I)=observer (ArithmeticTypingOffsetParameters.subst_parameters f P) (subst_term f U) (subst_term f I).
Proof. reflexivity. Qed.
Lemma package_rename P f:rename_formula f (package P)=package (ArithmeticTypingOffsetParameters.rename_parameters f P).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,conditions_rename,observer_rename,ArithmeticTypingOffsetParameters.up_parameters_rename;reflexivity. Qed.
Definition ready G P U I (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (F:derives G (Le floor (ArithmeticTypingOffsetParameters.src_bound P)))
 (MU:derives G (ArithmeticHereditaryFacts.model Zero (ArithmeticTypingOffsetParameters.out_original P)
   (Succ (ArithmeticTypingOffsetParameters.out_bound P)) U (Succ Zero)))
 (MI:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup entry (ArithmeticTypingOffsetParameters.out_aux P)
   (Succ (ArithmeticTypingOffsetParameters.out_aux_bound P)) I (Succ entry))):derives G (conditions (observer P U I)).
Proof.
 pose proof (ArithmeticTypingOffsetModels.source_target_bound G P MP) as ST.
 assert (sx:derives G (Le (ArithmeticTypedModelSyntax.syntax_limit Zero) (ArithmeticTypingOffsetParameters.out_bound P))) by
 (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact F|exact ST]]).
 assert (nm:derives G (Le (ArithmeticTypedModelSyntax.normal_limit Zero) (ArithmeticTypingOffsetParameters.out_aux_bound P))) by
 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact F|eapply transitive;[exact ST|apply ArithmeticTypingOffsetSetup.original_auxiliary_capacity;exact MP]]]).
 apply and_intro;[exact (ArithmeticTypingOffsetModels.target_original G P MP)|apply and_intro;[exact (ArithmeticTypingOffsetSetup.target_auxiliary G P MP)|]].
 apply and_intro;[exact MU|apply and_intro;[exact MI|apply and_intro;[|apply eq_reflexivity]]].
 unfold ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds.
 apply and_intro;[eapply transitive;[|exact sx];unfold ArithmeticTypedModelSyntax.syntax_limit;
  eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|apply and_intro].
 - eapply transitive;[|exact sx];unfold ArithmeticTypedModelSyntax.syntax_limit;eapply transitive;apply ArithmeticDigitBounds.extend_left.
 - apply and_intro;[eapply transitive;[|exact nm];unfold ArithmeticTypedModelSyntax.normal_limit;apply ArithmeticDigitBounds.extend_left|
   unfold entry,ArithmeticTypedModelSyntax.entry_limit;apply ArithmeticDigitBounds.extend_left].
Defined.
Definition pack G P U I (BU:derives G (Le U worker_cap)) (BI:derives G (Le I entry_cap))
 (M:derives G (conditions (observer P U I))):derives G (package P).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>I|_=>U end)).
 - intros [|[|i]] HI;try lia;[eapply transitive;[exact BI|apply ArithmeticDigitBounds.extend_left]|
   eapply transitive;[exact BU|apply ArithmeticAdditionCancellation.extend_right]].
 - rewrite ArithmeticTypedLiftModelActions.normal_conditions_subst,observer_subst,ArithmeticTypingOffsetParameters.parameters_assign;exact M.
Defined.
Definition after_worker G P U (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (F:derives G (Le floor (ArithmeticTypingOffsetParameters.src_bound P))) (BU:derives G (Le U worker_cap))
 (MU:derives G (ArithmeticHereditaryFacts.model Zero (ArithmeticTypingOffsetParameters.out_original P)
   (Succ (ArithmeticTypingOffsetParameters.out_bound P)) U (Succ Zero))):derives G (package P).
Proof.
 pose proof (renaming _ _ Datatypes.S MP) as PP;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PP.
 pose proof (renaming _ _ Datatypes.S F) as PF.
 pose proof (renaming _ _ Datatypes.S BU) as PB.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite ArithmeticHereditaryFacts.model_rename in PU.
 eapply ex_elim;[exact (ArithmeticEnvironmentInvariantProgram.exists_model G Lookup entry (ArithmeticTypingOffsetParameters.out_aux P)
   (Succ (ArithmeticTypingOffsetParameters.out_aux_bound P)) (Succ entry))|].
 unfold shift_formula;rewrite package_rename.
 eapply (pack _ (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (shift_term U) (Var 0));
 [apply under;exact PB|eapply and_left;apply here|].
 eapply ready;[apply under;exact PP|apply under;exact PF|apply under;exact PU|eapply and_right;apply here].
Defined.
Definition construct G P (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (F:derives G (Le floor (ArithmeticTypingOffsetParameters.src_bound P))):derives G (package P).
Proof.
 pose proof (renaming _ _ Datatypes.S MP) as PP;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PP.
 pose proof (renaming _ _ Datatypes.S F) as PF.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G Zero (ArithmeticTypingOffsetParameters.out_original P)
   (Succ (ArithmeticTypingOffsetParameters.out_bound P)) (Succ Zero))|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_worker _ (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (Var 0));
 [apply under;exact PP|apply under;exact PF|eapply and_left;apply here|eapply and_right;apply here].
Defined.
End ArithmeticFusedOffsetObserver.
Print Assumptions ArithmeticFusedOffsetObserver.ready.
Print Assumptions ArithmeticFusedOffsetObserver.construct.
