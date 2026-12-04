(** The two constructed quotation models retain the literal ReadN relation, paired environment relation, and universal self-readback law with computed capacities. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentQuotationSyntax ArithmeticEnvironmentQuotation ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentInvariantProgram ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence ArithmeticFiniteSetActions ArithmeticWitnessAssignments ArithmeticQuoteEnvelopes ArithmeticNeutralTraceSetup.
Module ArithmeticEnvironmentQuotationModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition instance V R m N A J U M:=ArithmeticEnvironmentQuotationSyntax.EnvironmentQuotationParameters V R m N A J U M.
Definition read_size V:=ArithmeticQuoteEnvelopes.limit V.
Definition env_size V A:=ArithmeticEnvironmentReadbackProgram.query A A A (read_size V).
Definition cap V A:=Add (ArithmeticFiniteSetActions.capacity (Succ (read_size V))) (ArithmeticFiniteSetActions.capacity (Succ (env_size V A))).
Lemma instance_rename V R m N A J U M f : ArithmeticEnvironmentQuotationSyntax.rename_parameters f (instance V R m N A J U M)=instance (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f N) (rename_term f A) (rename_term f J) (rename_term f U) (rename_term f M).
Proof. reflexivity. Qed.
Lemma read_size_rename V f : rename_term f (read_size V)=read_size (rename_term f V).
Proof. unfold read_size;apply ArithmeticQuoteEnvelopes.limit_rename. Qed.
Lemma env_size_rename V A f : rename_term f (env_size V A)=env_size (rename_term f V) (rename_term f A).
Proof. unfold env_size;rewrite ArithmeticEnvironmentReadbackProgram.query_rename,read_size_rename;reflexivity. Qed.
Lemma cap_rename V A f : rename_term f (cap V A)=cap (rename_term f V) (rename_term f A).
Proof. unfold cap,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite read_size_rename,env_size_rename;reflexivity. Qed.
Lemma instance_subst V R m N A J U M f : ArithmeticEnvironmentQuotationSyntax.subst_parameters f (instance V R m N A J U M)=instance (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f N) (subst_term f A) (subst_term f J) (subst_term f U) (subst_term f M).
Proof. reflexivity. Qed.
Lemma read_size_subst V f : subst_term f (read_size V)=read_size (subst_term f V).
Proof. unfold read_size;apply ArithmeticQuoteEnvelopes.limit_subst. Qed.
Lemma env_size_subst V A f : subst_term f (env_size V A)=env_size (subst_term f V) (subst_term f A).
Proof. unfold env_size;rewrite ArithmeticEnvironmentReadbackProgram.query_subst,read_size_subst;reflexivity. Qed.
Lemma cap_subst V A f : subst_term f (cap V A)=cap (subst_term f V) (subst_term f A).
Proof. unfold cap,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite read_size_subst,env_size_subst;reflexivity. Qed.
Definition read_model V R m U:=ArithmeticNormalizedFacts.model (read_size V) R m U (Succ (read_size V)).
Definition env_model V A U M:=ArithmeticEnvironmentReadbackProgram.model (env_size V A) U (Succ (read_size V)) M (Succ (env_size V A)).
Definition law V R m N A J U M:=All (ArithmeticEnvironmentQuotationSyntax.property (instance V R m N A J U M)).
Definition point V R m N A J U M:=And (read_model V R m U) (And (env_model V A U M) (law V R m N A J U M)).
Lemma parameters_lift P f : ArithmeticEnvironmentQuotationSyntax.subst_parameters (lift_subst f)
 (ArithmeticEnvironmentQuotationSyntax.rename_parameters Datatypes.S P)=
 ArithmeticEnvironmentQuotationSyntax.rename_parameters Datatypes.S (ArithmeticEnvironmentQuotationSyntax.subst_parameters f P).
Proof.
 unfold ArithmeticEnvironmentQuotationSyntax.subst_parameters,ArithmeticEnvironmentQuotationSyntax.rename_parameters;
 rewrite !ArithmeticEnvironmentQuotationSyntax.map_parameters_compose;
 apply ArithmeticEnvironmentQuotationSyntax.map_parameters_ext;intro t;apply lift_shift.
Qed.
Lemma read_model_rename V R m U f : rename_formula f (read_model V R m U)=read_model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f U).
Proof. unfold read_model;rewrite ArithmeticNormalizedFacts.model_rename;cbn [rename_term];rewrite !read_size_rename,?env_size_rename;reflexivity. Qed.
Lemma env_model_rename V A U M f : rename_formula f (env_model V A U M)=env_model (rename_term f V) (rename_term f A) (rename_term f U) (rename_term f M).
Proof. unfold env_model;rewrite ArithmeticEnvironmentReadbackProgram.model_rename;cbn [rename_term];rewrite !read_size_rename,?env_size_rename;reflexivity. Qed.
Lemma law_rename V R m N A J U M f : rename_formula f (law V R m N A J U M)=law (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f N) (rename_term f A) (rename_term f J) (rename_term f U) (rename_term f M).
Proof. unfold law;cbn [rename_formula];rewrite ArithmeticEnvironmentQuotationSyntax.property_rename,instance_rename;reflexivity. Qed.
Lemma point_rename V R m N A J U M f : rename_formula f (point V R m N A J U M)=point (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f N) (rename_term f A) (rename_term f J) (rename_term f U) (rename_term f M).
Proof. unfold point;cbn [rename_formula];rewrite read_model_rename,env_model_rename,law_rename;reflexivity. Qed.
Lemma read_model_subst V R m U f : subst_formula f (read_model V R m U)=read_model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f U).
Proof. unfold read_model;rewrite ArithmeticNeutralTraceSetup.normalized_subst;cbn [subst_term];rewrite !read_size_subst,?env_size_subst;reflexivity. Qed.
Lemma env_model_subst V A U M f : subst_formula f (env_model V A U M)=env_model (subst_term f V) (subst_term f A) (subst_term f U) (subst_term f M).
Proof. unfold env_model;rewrite ArithmeticEnvironmentReadbackProgram.model_subst;cbn [subst_term];rewrite !read_size_subst,?env_size_subst;reflexivity. Qed.
Lemma law_subst V R m N A J U M f : subst_formula f (law V R m N A J U M)=law (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f N) (subst_term f A) (subst_term f J) (subst_term f U) (subst_term f M).
Proof. unfold law;cbn [subst_formula];unfold ArithmeticEnvironmentQuotationSyntax.property;rewrite ArithmeticEnvironmentQuotationSyntax.at_subst,parameters_lift,instance_subst;reflexivity. Qed.
Lemma point_subst V R m N A J U M f : subst_formula f (point V R m N A J U M)=point (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f N) (subst_term f A) (subst_term f J) (subst_term f U) (subst_term f M).
Proof. unfold point;cbn [subst_formula];rewrite read_model_subst,env_model_subst,law_subst;reflexivity. Qed.
Definition package V R m N A J:=exists_block 2 (cap V A)
 (point (up 2 V) (up 2 R) (up 2 m) (up 2 N) (up 2 A) (up 2 J) (Var 1) (Var 0)).
Lemma package_rename V R m N A J f : rename_formula f (package V R m N A J)=package
 (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f N) (rename_term f A) (rename_term f J).
Proof. unfold package;rewrite block_rename,cap_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition introduce G V R m N A J U M
 (BU:derives G (Le U (ArithmeticFiniteSetActions.capacity (Succ (read_size V)))))
 (BM:derives G (Le M (ArithmeticFiniteSetActions.capacity (Succ (env_size V A)))))
 (HP:derives G (point V R m N A J U M)) : derives G (package V R m N A J).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>M|_=>U end)).
 - intros [|[|z]] Hz;try lia;eapply transitive;[exact BM|apply extend_left|exact BU|apply extend_right].
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up;exact HP.
Defined.

End ArithmeticEnvironmentQuotationModels.
