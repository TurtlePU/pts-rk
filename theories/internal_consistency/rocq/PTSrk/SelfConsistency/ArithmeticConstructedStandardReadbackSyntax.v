(** Three bounded witnesses for the original ReadN relation: its genuine original and normalized models and actual readback code. Fixed elementary bounds depend only on the source common carrier; no auxiliary trace tables remain in the public result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardTraceParameters ArithmeticStandardTraceLimits ArithmeticStandardTraceModelSyntax ArithmeticStandardChainSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticWitnessAssignments.
Module ArithmeticConstructedStandardReadbackSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition instance B R N H S:=ArithmeticStandardTraceParameters.StandardTraceParameters B B R B N B H B S Zero Zero Zero Zero Zero Zero Zero Zero Zero.
Lemma instance_rename B R N H S f : ArithmeticStandardTraceParameters.rename_parameters f (instance B R N H S)=instance (rename_term f B) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f S).
Proof. reflexivity. Qed.
Lemma instance_subst B R N H S f : ArithmeticStandardTraceParameters.subst_parameters f (instance B R N H S)=instance (subst_term f B) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f S).
Proof. reflexivity. Qed.
Definition template B:=instance B Zero Zero Zero Zero.
Definition syntax_bound B:=ArithmeticStandardTraceLimits.syntax_limit (template B).
Lemma syntax_bound_rename B f : rename_term f (syntax_bound B)=syntax_bound (rename_term f B).
Proof. unfold syntax_bound,template;rewrite ArithmeticStandardTraceLimits.syntax_limit_rename,instance_rename;reflexivity. Qed.
Lemma syntax_bound_subst B f : subst_term f (syntax_bound B)=syntax_bound (subst_term f B).
Proof. unfold syntax_bound,template;rewrite ArithmeticStandardTraceLimits.syntax_limit_subst,instance_subst;reflexivity. Qed.
Lemma syntax_bound_instance B R N H S : ArithmeticStandardTraceLimits.syntax_limit (instance B R N H S)=syntax_bound B.
Proof. reflexivity. Qed.
Definition normal_bound B:=ArithmeticStandardTraceLimits.erasure_limit (template B).
Lemma normal_bound_rename B f : rename_term f (normal_bound B)=normal_bound (rename_term f B).
Proof. unfold normal_bound,template;rewrite ArithmeticStandardTraceLimits.erasure_limit_rename,instance_rename;reflexivity. Qed.
Lemma normal_bound_subst B f : subst_term f (normal_bound B)=normal_bound (subst_term f B).
Proof. unfold normal_bound,template;rewrite ArithmeticStandardTraceLimits.erasure_limit_subst,instance_subst;reflexivity. Qed.
Lemma normal_bound_instance B R N H S : ArithmeticStandardTraceLimits.erasure_limit (instance B R N H S)=normal_bound B.
Proof. reflexivity. Qed.
Definition model_storage B:=ArithmeticStandardTraceLimits.storage (template B).
Lemma model_storage_rename B f : rename_term f (model_storage B)=model_storage (rename_term f B).
Proof. unfold model_storage,template;rewrite ArithmeticStandardTraceLimits.storage_rename,instance_rename;reflexivity. Qed.
Lemma model_storage_subst B f : subst_term f (model_storage B)=model_storage (subst_term f B).
Proof. unfold model_storage,template;rewrite ArithmeticStandardTraceLimits.storage_subst,instance_subst;reflexivity. Qed.
Lemma model_storage_instance B R N H S : ArithmeticStandardTraceLimits.storage (instance B R N H S)=model_storage B.
Proof. reflexivity. Qed.
Definition storage B:=Add (model_storage B) (normal_bound B).
Lemma storage_rename B f : rename_term f (storage B)=storage (rename_term f B).
Proof. unfold storage;cbn [rename_term];rewrite model_storage_rename,normal_bound_rename;reflexivity. Qed.
Lemma storage_subst B f : subst_term f (storage B)=storage (subst_term f B).
Proof. unfold storage;cbn [subst_term];rewrite model_storage_subst,normal_bound_subst;reflexivity. Qed.
Definition point B n t c R N d:=And (ArithmeticCheckerFacts.model (syntax_bound B) R (Succ (syntax_bound B))) (And (ArithmeticNormalizedFacts.model (normal_bound B) R (Succ (syntax_bound B)) N (Succ (normal_bound B))) (ArithmeticNormalizedFacts.fact N (Succ (normal_bound B)) ArithmeticNormalizedProgram.ReadN [n;t;d;c])).
Lemma point_rename B n t c R N d f : rename_formula f (point B n t c R N d)=point (rename_term f B) (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f R) (rename_term f N) (rename_term f d).
Proof. unfold point,ArithmeticNormalizedFacts.fact;cbn [rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename,fact_rename;cbn [rename_term];rewrite syntax_bound_rename,normal_bound_rename;reflexivity. Qed.
Lemma point_subst B n t c R N d f : subst_formula f (point B n t c R N d)=point (subst_term f B) (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f R) (subst_term f N) (subst_term f d).
Proof. unfold point,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticNeutralTraceSetup.normalized_subst,fact_subst;cbn [subst_term];rewrite syntax_bound_subst,normal_bound_subst;reflexivity. Qed.
Lemma point_bounded B n t c R N d : bounded (point B n t c R N d).
Proof. apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|apply bounded_and;[apply ArithmeticNeutralTraceSetup.normalized_bounded|apply ArithmeticNormalizedFacts.fact_bounded]]. Qed.
Definition package B n t c:=exists_block 3 (storage B) (point (up 3 B) (up 3 n) (up 3 t) (up 3 c) (Var 2) (Var 1) (Var 0)).
Lemma package_rename B n t c f : rename_formula f (package B n t c)=package (rename_term f B) (rename_term f n) (rename_term f t) (rename_term f c).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,!up_rename;cbn [rename_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma package_subst B n t c f : subst_formula f (package B n t c)=package (subst_term f B) (subst_term f n) (subst_term f t) (subst_term f c).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;cbn [subst_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma package_bounded B n t c : bounded (package B n t c).
Proof. apply exists_bounded,point_bounded. Qed.
Definition introduce G B n t c R N d (BR:derives G (Le R (model_storage B))) (BN:derives G (Le N (model_storage B))) (HP:derives G (point B n t c R N d)) : derives G (package B n t c).
Proof. unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun k=>match k with 2=>R|1=>N|_=>d end)).
 - intros [|[|[|k]]] HK;try lia;cbn.
   + eapply transitive;[apply reflects;exact (field_bound G N (Succ (normal_bound B)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;c] 2 (and_right _ _ _ (and_right _ _ _ HP)))|apply extend_left].
   + eapply transitive;[exact BN|apply extend_right].
   + eapply transitive;[exact BR|apply extend_right].
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP.
Defined.
Definition original G B R N H S (HM:derives G (ArithmeticStandardChainSyntax.common B R N H S)) : derives G (ArithmeticStandardTraceModelSyntax.original (instance B R N H S)).
Proof. unfold ArithmeticStandardTraceModelSyntax.original;apply and_intro;[exact (ArithmeticStandardChainSyntax.original G B B B B R N H S HM)|apply and_intro;[exact (ArithmeticStandardChainSyntax.normal G B B B B R N H S HM)|apply and_intro;[exact (ArithmeticStandardChainSyntax.head G B B B B R N H S HM)|apply and_intro;[exact (ArithmeticStandardChainSyntax.standard G B B B B R N H S HM)|apply eq_reflexivity]]]]. Defined.

End ArithmeticConstructedStandardReadbackSyntax.
