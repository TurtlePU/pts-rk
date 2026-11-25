(** Construct a positive-capacity hereditary worker on the exact original
    and typing tables of the future prefix. The two typing inclusions then
    hold by reflexivity, and the worker graph is constructed inside EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticFiniteSetActions ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryFacts ArithmeticEnvironmentInvariantProgram ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentShiftSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticFusedFutureTyping ArithmeticFusedFutureZeroImage.
Module ArithmeticFusedFutureCommonObserver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module T:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation rn:=rename_term.
Definition observer Q w U I:=HereditaryNormalParameters (P.out_bound Q) (P.out_aux_bound Q) w (T.entry_limit w) (P.out_original Q) (P.out_aux Q) U I.
Definition room Q w:=And (Le (T.syntax_limit w) (P.out_bound Q)) (Le (T.normal_limit w) (P.out_aux_bound Q)).
Definition both Q w U I:=And (ArithmeticFusedFutureTyping.interpretation Q (observer Q w U I)) (ArithmeticFusedFutureZeroImage.shared Q (observer Q w U I)).
Definition storage w:=Add (cap (Succ w)) (cap (Succ (T.entry_limit w))).
Definition family Q w:=exists_block 2 (storage w) (conditions (observer (P.up_parameters 2 Q) (up 2 w) (Var 1) (Var 0))).
Lemma obs_ren Q w U I f:rename_parameters f (observer Q w U I)=observer (P.rename_parameters f Q) (rn f w) (rn f U) (rn f I).
Proof. unfold rename_parameters,observer,map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table worker_table entry_table];f_equal;apply T.entry_limit_rename. Qed.
Lemma obs_sub Q w U I f:subst_parameters f (observer Q w U I)=observer (P.subst_parameters f Q) (subst_term f w) (subst_term f U) (subst_term f I).
Proof. unfold subst_parameters,observer,map_parameters;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table worker_table entry_table];f_equal;apply T.entry_limit_subst. Qed.
Lemma both_ren Q w U I f:rename_formula f (both Q w U I)=both (P.rename_parameters f Q) (rn f w) (rn f U) (rn f I).
Proof. unfold both;cbn [rename_formula];rewrite ArithmeticFusedFutureTyping.interpretation_ren,ArithmeticFusedFutureZeroImage.shared_ren,obs_ren;reflexivity. Qed.
Lemma family_ren Q w f:rename_formula f (family Q w)=family (P.rename_parameters f Q) (rn f w).
Proof. unfold family;rewrite ArithmeticBoundedClauseSyntax.block_rename,conditions_rename,obs_ren,P.up_parameters_rename,ArithmeticBoundedClauseSyntax.up_rename;unfold storage,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite T.entry_limit_rename;reflexivity. Qed.
Lemma room_ren Q w f:rename_formula f (room Q w)=room (P.rename_parameters f Q) (rn f w).
Proof. unfold room;cbn [rename_formula];rewrite T.syntax_limit_rename,T.normal_limit_rename;reflexivity. Qed.
Definition ready G Q w U I (M:derives G (ArithmeticTypingOffsetSetup.conditions Q)) (R:derives G (room Q w))
 (U0:derives G (ArithmeticHereditaryFacts.model w (P.out_original Q) (Succ (P.out_bound Q)) U (Succ w)))
 (I0:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup (T.entry_limit w) (P.out_aux Q) (Succ (P.out_aux_bound Q)) I (Succ (T.entry_limit w)))):
 derives G (both Q w U I).
Proof.
 assert (V:derives G (conditions (observer Q w U I))).
 { apply and_intro;[exact (ArithmeticTypingOffsetModels.target_original G Q M)|apply and_intro;[exact (ArithmeticTypingOffsetSetup.target_auxiliary G Q M)|]].
   apply and_intro;[exact U0|apply and_intro;[exact I0|apply and_intro;[|apply eq_reflexivity]]].
   unfold ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds.
   apply and_intro;[eapply transitive;[|exact (and_left _ _ _ R)];unfold T.syntax_limit;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|apply and_intro].
   - eapply transitive;[|exact (and_left _ _ _ R)];unfold T.syntax_limit;eapply transitive;apply ArithmeticDigitBounds.extend_left.
   - apply and_intro;[eapply transitive;[|exact (and_right _ _ _ R)];unfold T.normal_limit;apply ArithmeticDigitBounds.extend_left|unfold T.entry_limit;apply ArithmeticDigitBounds.extend_left]. }
 apply and_intro;unfold ArithmeticFusedFutureTyping.interpretation,ArithmeticFusedFutureZeroImage.shared;repeat first [exact M|exact V|apply reflexive|apply and_intro].
Defined.
Definition book G Q w U I (BU:derives G (Le U (cap (Succ w)))) (BI:derives G (Le I (cap (Succ (T.entry_limit w)))))
 (H:derives G (both Q w U I)):derives G (family Q w).
Proof. eapply (ArithmeticWitnessAssignments.witnesses G 2 _ _ (fun i:nat=>match i with 0=>I|_=>U end)).
 - intros [|[|i]] l;try lia;first [eapply transitive;[exact BI|apply ArithmeticDigitBounds.extend_left]|eapply transitive;[exact BU|apply ArithmeticAdditionCancellation.extend_right]].
 - rewrite ArithmeticTypedLiftModelActions.normal_conditions_subst,obs_sub,P.parameters_assign,!ArithmeticLocalAssignments.assign_up;eapply and_left;eapply and_right;eapply and_left;exact H.
Defined.
Definition entries G Q w U (M:derives G (ArithmeticTypingOffsetSetup.conditions Q)) (R:derives G (room Q w)) (BU:derives G (Le U (cap (Succ w))))
 (U0:derives G (ArithmeticHereditaryFacts.model w (P.out_original Q) (Succ (P.out_bound Q)) U (Succ w))):derives G (family Q w).
Proof. pose proof (renaming _ _ S M) as MM;rewrite ArithmeticTypingOffsetSetup.conditions_rename in MM. pose proof (renaming _ _ S R) as RR;rewrite room_ren in RR.
 pose proof (renaming _ _ S U0) as UU;rewrite ArithmeticHereditaryFacts.model_rename in UU. pose proof (renaming _ _ S BU) as B.
 eapply ex_elim;[exact (ArithmeticEnvironmentInvariantProgram.exists_model G Lookup (T.entry_limit w) (P.out_aux Q) (Succ (P.out_aux_bound Q)) (Succ (T.entry_limit w)))|].
 unfold shift_formula;rewrite family_ren;eapply (book _ _ _ (shift_term U) (Var 0));[apply under;exact B|unfold cap;rewrite <-T.entry_limit_rename;eapply and_left;apply here|].
 eapply ready;[apply under;exact MM|apply under;exact RR|apply under;exact UU|rewrite <-T.entry_limit_rename;eapply and_right;apply here].
Defined.
Definition construct G Q w (M:derives G (ArithmeticTypingOffsetSetup.conditions Q)) (R:derives G (room Q w)):derives G (family Q w).
Proof. pose proof (renaming _ _ S M) as MM;rewrite ArithmeticTypingOffsetSetup.conditions_rename in MM. pose proof (renaming _ _ S R) as RR;rewrite room_ren in RR.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G w (P.out_original Q) (Succ (P.out_bound Q)) (Succ w))|].
 unfold shift_formula;rewrite family_ren;eapply (entries _ _ _ (Var 0));[apply under;exact MM|apply under;exact RR|eapply and_left;apply here|eapply and_right;apply here].
Defined.
End ArithmeticFusedFutureCommonObserver.
Print Assumptions ArithmeticFusedFutureCommonObserver.construct.
