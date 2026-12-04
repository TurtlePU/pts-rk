(** Four actual finite models for raw substitution interchange, with explicit elementary carriers and one exponential code bound. The lookup model uses the original raw syntax table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawReplacementTotalSetup ArithmeticHereditaryFacts ArithmeticEnvironmentMapProgram ArithmeticHornModelSubstitution ArithmeticIteratedEnvironmentModelActions ArithmeticFiniteSetActions ArithmeticWitnessAssignments ArithmeticIteratedEnvironmentBounds ArithmeticRawSubstitutionModelSyntax.
Module ArithmeticRawInterchangeModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition size (Q:ArithmeticRawReplacementTotalSetup.parameters):=ArithmeticRawReplacementTotalSetup.bound Q.
Definition completion_size Q:=Add (size Q) (Add (invoke Shift [size Q;size Q;size Q]) (Add (invoke Natural [Zero;Zero]) (ArithmeticRawSubstitutionModelSyntax.target (size Q)))).
Definition map_size Q:=Add (invoke Context [size Q;size Q;size Q]) (invoke Lookup [size Q;size Q;size Q;size Q]).
Definition lookup_size Q:=invoke Positive [size Q;size Q;size Q].
Definition sum_size Q:=Add (size Q) (Add (completion_size Q) (Add (map_size Q) (lookup_size Q))).
Definition cap Q:=capacity (Succ (sum_size Q)).
Lemma size_rename Q f : rename_term f (size Q)=size (ArithmeticRawReplacementTotalSetup.rename_parameters f Q).
Proof. unfold size;cbn [rename_term];rewrite !ArithmeticRawReplacementTotalSetup.bound_rename;reflexivity. Qed.
Lemma size_subst Q f : subst_term f (size Q)=size (ArithmeticRawReplacementTotalSetup.subst_parameters f Q).
Proof. unfold size;cbn [subst_term];rewrite !ArithmeticRawReplacementTotalSetup.bound_subst;reflexivity. Qed.
Lemma completion_size_rename Q f : rename_term f (completion_size Q)=completion_size (ArithmeticRawReplacementTotalSetup.rename_parameters f Q).
Proof. unfold completion_size;cbn [rename_term];rewrite !invoke_rename,ArithmeticRawSubstitutionModelSyntax.target_rename;cbn [map];rewrite !size_rename;reflexivity. Qed.
Lemma completion_size_subst Q f : subst_term f (completion_size Q)=completion_size (ArithmeticRawReplacementTotalSetup.subst_parameters f Q).
Proof. unfold completion_size;cbn [subst_term];rewrite !invoke_subst,ArithmeticRawSubstitutionModelSyntax.target_subst;cbn [map];rewrite !size_subst;reflexivity. Qed.
Lemma map_size_rename Q f : rename_term f (map_size Q)=map_size (ArithmeticRawReplacementTotalSetup.rename_parameters f Q).
Proof. unfold map_size;cbn [rename_term];rewrite !invoke_rename;cbn [map];rewrite !size_rename;reflexivity. Qed.
Lemma map_size_subst Q f : subst_term f (map_size Q)=map_size (ArithmeticRawReplacementTotalSetup.subst_parameters f Q).
Proof. unfold map_size;cbn [subst_term];rewrite !invoke_subst;cbn [map];rewrite !size_subst;reflexivity. Qed.
Lemma lookup_size_rename Q f : rename_term f (lookup_size Q)=lookup_size (ArithmeticRawReplacementTotalSetup.rename_parameters f Q).
Proof. unfold lookup_size;cbn [rename_term];rewrite !invoke_rename;cbn [map];rewrite !size_rename;reflexivity. Qed.
Lemma lookup_size_subst Q f : subst_term f (lookup_size Q)=lookup_size (ArithmeticRawReplacementTotalSetup.subst_parameters f Q).
Proof. unfold lookup_size;cbn [subst_term];rewrite !invoke_subst;cbn [map];rewrite !size_subst;reflexivity. Qed.
Lemma sum_size_rename Q f : rename_term f (sum_size Q)=sum_size (ArithmeticRawReplacementTotalSetup.rename_parameters f Q).
Proof. unfold sum_size;cbn [rename_term];rewrite !size_rename,!completion_size_rename,!map_size_rename,!lookup_size_rename;reflexivity. Qed.
Lemma sum_size_subst Q f : subst_term f (sum_size Q)=sum_size (ArithmeticRawReplacementTotalSetup.subst_parameters f Q).
Proof. unfold sum_size;cbn [subst_term];rewrite !size_subst,!completion_size_subst,!map_size_subst,!lookup_size_subst;reflexivity. Qed.
Lemma cap_rename Q f : rename_term f (cap Q)=cap (ArithmeticRawReplacementTotalSetup.rename_parameters f Q).
Proof. unfold cap,capacity;cbn [rename_term];rewrite !sum_size_rename;reflexivity. Qed.
Lemma cap_subst Q f : subst_term f (cap Q)=cap (ArithmeticRawReplacementTotalSetup.subst_parameters f Q).
Proof. unfold cap,capacity;cbn [subst_term];rewrite !sum_size_subst;reflexivity. Qed.
Definition instance Q A R H U J K:=ArithmeticRawInterchangeSetup.RawInterchangeParameters Q A R H (completion_size Q) U (map_size Q) J (lookup_size Q) K.
Lemma instance_rename Q A R H U J K f : ArithmeticRawInterchangeSetup.rename_parameters f (instance Q A R H U J K)=
 instance (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f A) (rename_term f R) (rename_term f H) (rename_term f U) (rename_term f J) (rename_term f K).
Proof.
 unfold instance,ArithmeticRawInterchangeSetup.rename_parameters,ArithmeticRawInterchangeSetup.map_parameters;
 cbn [ArithmeticRawInterchangeSetup.total ArithmeticRawInterchangeSetup.input_bound ArithmeticRawInterchangeSetup.input_table ArithmeticRawInterchangeSetup.worker_table ArithmeticRawInterchangeSetup.completion_bound ArithmeticRawInterchangeSetup.completion_table ArithmeticRawInterchangeSetup.map_bound ArithmeticRawInterchangeSetup.map_table ArithmeticRawInterchangeSetup.lookup_bound ArithmeticRawInterchangeSetup.lookup_table].
 rewrite completion_size_rename,map_size_rename,lookup_size_rename;reflexivity.
Qed.
Lemma instance_subst Q A R H U J K f : ArithmeticRawInterchangeSetup.subst_parameters f (instance Q A R H U J K)=
 instance (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f A) (subst_term f R) (subst_term f H) (subst_term f U) (subst_term f J) (subst_term f K).
Proof.
 unfold instance,ArithmeticRawInterchangeSetup.subst_parameters,ArithmeticRawInterchangeSetup.map_parameters;
 cbn [ArithmeticRawInterchangeSetup.total ArithmeticRawInterchangeSetup.input_bound ArithmeticRawInterchangeSetup.input_table ArithmeticRawInterchangeSetup.worker_table ArithmeticRawInterchangeSetup.completion_bound ArithmeticRawInterchangeSetup.completion_table ArithmeticRawInterchangeSetup.map_bound ArithmeticRawInterchangeSetup.map_table ArithmeticRawInterchangeSetup.lookup_bound ArithmeticRawInterchangeSetup.lookup_table].
 rewrite completion_size_subst,map_size_subst,lookup_size_subst;reflexivity.
Qed.
Definition worker Q H:=ArithmeticHereditaryFacts.model (size Q) (ArithmeticRawReplacementTotalSetup.syntax_table Q) (Succ (size Q)) H (Succ (size Q)).
Definition completion Q U:=ArithmeticCheckerFacts.model (completion_size Q) U (Succ (completion_size Q)).
Definition mapping Q U J:=ArithmeticEnvironmentMapProgram.model (map_size Q) U (Succ (completion_size Q)) J (Succ (map_size Q)).
Definition lookup Q K:=ArithmeticHereditaryFacts.model (lookup_size Q) (ArithmeticRawReplacementTotalSetup.syntax_table Q) (Succ (size Q)) K (Succ (lookup_size Q)).
Lemma worker_rename Q H f : rename_formula f (worker Q H)=worker (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f H).
Proof. unfold worker;rewrite ArithmeticHereditaryFacts.model_rename;cbn [rename_term];rewrite ?size_rename,?completion_size_rename,?map_size_rename,?lookup_size_rename;reflexivity. Qed.
Lemma worker_subst Q H f : subst_formula f (worker Q H)=worker (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f H).
Proof. unfold worker;rewrite ArithmeticIteratedEnvironmentModelActions.hereditary_subst;cbn [subst_term];rewrite ?size_subst,?completion_size_subst,?map_size_subst,?lookup_size_subst;reflexivity. Qed.
Lemma completion_rename Q U f : rename_formula f (completion Q U)=completion (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f U).
Proof. unfold completion;rewrite ArithmeticCheckerFacts.model_rename;cbn [rename_term];rewrite ?size_rename,?completion_size_rename,?map_size_rename,?lookup_size_rename;reflexivity. Qed.
Lemma completion_subst Q U f : subst_formula f (completion Q U)=completion (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f U).
Proof. unfold completion;rewrite ArithmeticHornModelSubstitution.original_model_subst;cbn [subst_term];rewrite ?size_subst,?completion_size_subst,?map_size_subst,?lookup_size_subst;reflexivity. Qed.
Lemma mapping_rename Q U J f : rename_formula f (mapping Q U J)=mapping (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f U) (rename_term f J).
Proof. unfold mapping;rewrite ArithmeticEnvironmentMapProgram.model_rename;cbn [rename_term];rewrite ?size_rename,?completion_size_rename,?map_size_rename,?lookup_size_rename;reflexivity. Qed.
Lemma mapping_subst Q U J f : subst_formula f (mapping Q U J)=mapping (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f U) (subst_term f J).
Proof. unfold mapping;rewrite ArithmeticEnvironmentMapProgram.model_subst;cbn [subst_term];rewrite ?size_subst,?completion_size_subst,?map_size_subst,?lookup_size_subst;reflexivity. Qed.
Lemma lookup_rename Q K f : rename_formula f (lookup Q K)=lookup (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f K).
Proof. unfold lookup;rewrite ArithmeticHereditaryFacts.model_rename;cbn [rename_term];rewrite ?size_rename,?completion_size_rename,?map_size_rename,?lookup_size_rename;reflexivity. Qed.
Lemma lookup_subst Q K f : subst_formula f (lookup Q K)=lookup (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f K).
Proof. unfold lookup;rewrite ArithmeticIteratedEnvironmentModelActions.hereditary_subst;cbn [subst_term];rewrite ?size_subst,?completion_size_subst,?map_size_subst,?lookup_size_subst;reflexivity. Qed.
Definition point Q H U J K:=And (worker Q H) (And (completion Q U) (And (mapping Q U J) (lookup Q K))).
Definition package Q:=exists_block 4 (cap Q)
 (point (ArithmeticRawReplacementTotalSetup.up_parameters 4 Q) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_rename Q H U J K f : rename_formula f (point Q H U J K)=point (ArithmeticRawReplacementTotalSetup.rename_parameters f Q) (rename_term f H) (rename_term f U) (rename_term f J) (rename_term f K).
Proof. unfold point;cbn [rename_formula];rewrite worker_rename,completion_rename,mapping_rename,lookup_rename;reflexivity. Qed.
Lemma point_subst Q H U J K f : subst_formula f (point Q H U J K)=point (ArithmeticRawReplacementTotalSetup.subst_parameters f Q) (subst_term f H) (subst_term f U) (subst_term f J) (subst_term f K).
Proof. unfold point;cbn [subst_formula];rewrite worker_subst,completion_subst,mapping_subst,lookup_subst;reflexivity. Qed.
Lemma package_rename Q f : rename_formula f (package Q)=package (ArithmeticRawReplacementTotalSetup.rename_parameters f Q).
Proof. unfold package;rewrite block_rename,point_rename,ArithmeticRawReplacementTotalSetup.up_parameters_rename,cap_rename;reflexivity. Qed.
Definition introduce G Q H U J K (BH:derives G (Le H (cap Q))) (BU:derives G (Le U (cap Q)))
 (BJ:derives G (Le J (cap Q))) (BK:derives G (Le K (cap Q)))
 (HP:derives G (point Q H U J K)) : derives G (package Q).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun z=>match z with 0=>K|1=>J|2=>U|_=>H end)).
 - intros [|[|[|[|z]]]] Hz;try lia;assumption.
 - rewrite point_subst,ArithmeticRawReplacementTotalSetup.parameters_assign;exact HP.
Defined.
Definition worker_capacity G Q : derives G (Le (capacity (Succ (size Q))) (cap Q)).
Proof. apply ArithmeticIteratedEnvironmentBounds.capacity_monotone;apply extend_right. Defined.
Definition completion_capacity G Q : derives G (Le (capacity (Succ (completion_size Q))) (cap Q)).
Proof. apply ArithmeticIteratedEnvironmentBounds.capacity_monotone;eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition mapping_capacity G Q : derives G (Le (capacity (Succ (map_size Q))) (cap Q)).
Proof. apply ArithmeticIteratedEnvironmentBounds.capacity_monotone;eapply transitive;[apply extend_right|eapply transitive;apply extend_left]. Defined.
Definition lookup_capacity G Q : derives G (Le (capacity (Succ (lookup_size Q))) (cap Q)).
Proof. apply ArithmeticIteratedEnvironmentBounds.capacity_monotone;eapply transitive;[apply extend_left|eapply transitive;apply extend_left]. Defined.
Definition substitution_capacity G Q : derives G (Le (ArithmeticRawSubstitutionModelSyntax.target (size Q)) (completion_size Q)).
Proof. eapply transitive;[apply extend_left|eapply transitive;apply extend_left]. Defined.

End ArithmeticRawInterchangeModelSyntax.
