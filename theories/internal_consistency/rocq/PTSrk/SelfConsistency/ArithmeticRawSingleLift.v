(** Fixed actual models for agreement of raw replacement with ORIGINAL single substitution. No agreement or operation law is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticElementaryIdentityExport ArithmeticVariableListBounds ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSetup ArithmeticModelCarrier ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupTotalSyntax ArithmeticVariableLookup ArithmeticEnvironmentLookupFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleOperations.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupShift ArithmeticEnvironmentLookupShiftSyntax ArithmeticHereditaryConstructors ArithmeticShiftFunctionality ArithmeticIdentityEnvironmentViews ArithmeticIdentityEnvironmentFunctionality ArithmeticEnvironmentInsertionLift ArithmeticIdentityEnvironmentSyntax.
Module ArithmeticRawSingleLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Import ArithmeticRawSingleSetup.ArithmeticRawSingleSetup.
Import ArithmeticRawSingleOperations.ArithmeticRawSingleOperations.
Definition lifted F:=binary GExtend F (unary TVar Zero).
Lemma lifted_rename F rho : rename_term rho (lifted F)=lifted (rename_term rho F).
Proof. unfold lifted;rewrite binary_rename,unary_rename;reflexivity. Qed.
Definition selected_shift G P E F k u v (HM:derives G (conditions P))
 (BE:derives G (Le E (raw_bound P))) (BK:derives G (Le k (input_bound P))) (BU:derives G (Le u (input_bound P)))
 (HG:derives G (lookup P E k u)) (HS:derives G (raw P ArithmeticRawReplacementProgram.Map [E;F]))
 (HV:derives G (input P Shift [Zero;u;v])) : derives G (lookup P F k v).
Proof.
 pose proof (ArithmeticEnvironmentLookupShift.lookup_transport G (env_bound P) (syntax_table P) (Succ (syntax_bound P)) (env_table P)
 (lookup_bound P) (lookup_table P) E F k u (environment_model G P HM) (lookup_model G P HM) (lookup_capacity G P HM)
 (raw_map G P E F HM HS) (selected_recover G P E k u HM BE BK BU HG)) as EX.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HV) as PV;rewrite input_rename in PV.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite lookup_rename.
 eapply transport;[|eapply and_left;eapply and_right;apply here].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]].
 eapply ArithmeticShiftFunctionality.shift_unique;
 [apply syntax_model;relax PM|eapply and_right;eapply and_right;apply here|eapply input_lift;[relax PM|relax PV]].
Defined.
Definition selected_lift G P E F k u v (HM:derives G (conditions P))
 (BE:derives G (Le E (raw_bound P))) (BK:derives G (Le (Succ k) (input_bound P)))
 (BU:derives G (Le u (input_bound P))) (BF:derives G (Le (lifted F) (raw_bound P)))
 (HG:derives G (lookup P E k u)) (HS:derives G (raw P ArithmeticRawReplacementProgram.Map [E;F]))
 (HV:derives G (input P Shift [Zero;u;v])) : derives G (lookup P (lifted F) (Succ k) v).
Proof.
 eapply ArithmeticHereditaryConstructors.get_successor;
 [exact (lookup_model G P HM)|eapply selected_shift;[exact HM|exact BE|apply forget_successor;exact BK|exact BU|exact HG|exact HS|exact HV]|].
 eapply ArithmeticEnvironmentLookupShiftConstruction.head_bound;
 [eapply transitive;[exact BF|exact (raw_inclusion G P HM)]|
  eapply transitive;[exact BK|exact (input_inclusion G P HM)]|
  eapply transitive;[exact (input_field G P Shift [Zero;u;v] 2 HV)|exact (input_inclusion G P HM)]|
  exact (lookup_capacity G P HM)].
Defined.
Definition inserted_components G P n k I E F J I0 D (HM:derives G (conditions P))
 (HI:derives G (identity P n I)) (HE:derives G (inserted P k I E))
 (HS:derives G (raw P ArithmeticRawReplacementProgram.Map [E;F]))
 (BK:derives G (Le (Succ k) (input_bound P))) (BF:derives G (Le (lifted F) (raw_bound P)))
 (BJ:derives G (Le J (env_bound P)))
 (HV:derives G (ArithmeticIdentityEnvironmentViews.point (env_table P) (Succ (env_bound P)) n I0 D J)) :
 derives G (inserted P (Succ k) J (lifted F)).
Proof.
 pose proof (and_left _ _ _ HV) as EJ.
 pose proof (and_left _ _ _ (and_right _ _ _ HV)) as H0.
 pose proof (and_right _ _ _ (and_right _ _ _ HV)) as HD.
 pose proof (ArithmeticIdentityEnvironmentFunctionality.identity_unique G (syntax_bound P) (env_bound P) (syntax_table P) (env_table P) n I0 I
 (syntax_model G P HM) (environment_model G P HM) H0 HI) as EI.
 assert (HM0:derives G (environment P ArithmeticHereditaryProgram.EnvShift [I;D])) by
 (eapply transport;[|exact HD];split;[exact EI|split;[apply eq_reflexivity|exact tt]]).
 assert (BD:derives G (Le (lifted D) (env_bound P))) by (eapply left_equality;[exact EJ|exact BJ]).
 eapply transport;[|exact (ArithmeticEnvironmentInsertionLift.same_table G (syntax_bound P) (env_bound P) (syntax_table P) (env_table P)
 (insertion_bound P) (insertion_table P) k I E D F (unary TVar Zero) (syntax_model G P HM) (environment_model G P HM)
 (insertion_model G P HM) (insertion_capacity G P HM) (transitive _ _ _ _ BK (input_inclusion G P HM)) BD
 (transitive _ _ _ _ BF (raw_inclusion G P HM)) HE HM0 (raw_map G P E F HM HS))].
 split;[apply eq_reflexivity|split;[apply symmetry;exact EJ|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition inserted_lift G P n k I E F J (HM:derives G (conditions P))
 (HI:derives G (identity P n I)) (HE:derives G (inserted P k I E))
 (HS:derives G (raw P ArithmeticRawReplacementProgram.Map [E;F]))
 (BK:derives G (Le (Succ k) (input_bound P))) (BF:derives G (Le (lifted F) (raw_bound P)))
 (HJ:derives G (identity P (Succ n) J)) : derives G (inserted P (Succ k) J (lifted F)).
Proof.
 pose proof (ArithmeticIdentityEnvironmentViews.successor_view G (env_bound P) (syntax_table P) (Succ (syntax_bound P)) (env_table P) n J (environment_model G P HM) HJ) as EX.
 assert (BJ:derives G (Le J (env_bound P))) by (exact (environment_field G P ArithmeticHereditaryProgram.Identity [Succ n;J] 1 HJ)).
 pose proof (push 2 (env_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;try rewrite lifted_rename in PHM.
 pose proof (push 2 (env_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite identity_rename in PHI;try rewrite lifted_rename in PHI.
 pose proof (push 2 (env_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite inserted_rename in PHE;try rewrite lifted_rename in PHE.
 pose proof (push 2 (env_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite raw_rename in PHS;try rewrite lifted_rename in PHS.
 pose proof (push 2 (env_bound P) G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula] in PBK;try rewrite lifted_rename in PBK.
 pose proof (push 2 (env_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF;try rewrite lifted_rename in PBF.
 pose proof (push 2 (env_bound P) G _ BJ) as PBJ;unfold raise in PBJ;cbn [rename_formula] in PBJ;try rewrite lifted_rename in PBJ.
 unfold ArithmeticIdentityEnvironmentViews.result in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;rewrite inserted_rename,lifted_rename.
 eapply inserted_components;[relax PHM|relax PHI|relax PHE|relax PHS|relax PBK|relax PBF|relax PBJ|apply here].
Defined.
Definition next_data P n k F J:=And (identity P (Succ n) J) (And (scoped P (Succ n) J) (inserted P (Succ k) J (lifted F))).
Lemma next_data_rename P n k F J rho : rename_formula rho (next_data P n k F J)=next_data (rename_parameters rho P) (rename_term rho n) (rename_term rho k) (rename_term rho F) (rename_term rho J).
Proof. unfold next_data;cbn [rename_formula];rewrite identity_rename,scoped_rename,inserted_rename,lifted_rename;reflexivity. Qed.
Lemma next_data_subst P n k F J rho : subst_formula rho (next_data P n k F J)=next_data (subst_parameters rho P) (subst_term rho n) (subst_term rho k) (subst_term rho F) (subst_term rho J).
Proof. unfold next_data;cbn [subst_formula];rewrite identity_subst,scoped_subst,inserted_subst;reflexivity. Qed.
Definition certificate P n k F:=BEx (env_bound P) (next_data (rename_parameters Datatypes.S P) (shift_term n) (shift_term k) (shift_term F) (Var 0)).
Lemma certificate_rename P n k F rho : rename_formula rho (certificate P n k F)=certificate (rename_parameters rho P) (rename_term rho n) (rename_term rho k) (rename_term rho F).
Proof. unfold certificate,BEx;cbn [rename_formula];rewrite next_data_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Definition next_identity G P n k I E F (HM:derives G (conditions P))
 (HI:derives G (identity P n I)) (HE:derives G (inserted P k I E))
 (HS:derives G (raw P ArithmeticRawReplacementProgram.Map [E;F]))
 (BK:derives G (Le (Succ k) (input_bound P))) (BF:derives G (Le (lifted F) (raw_bound P)))
 (BN:derives G (Le (Succ n) (input_bound P))) : derives G (certificate P n k F).
Proof.
 pose proof (ArithmeticElementaryIdentityExport.identity_at G (input_bound P) (syntax_bound P) (env_bound P) (syntax_table P) (env_table P) (Succ n)
 (syntax_model G P HM) (environment_model G P HM) (identity_syntax_capacity G P HM) (identity_environment_capacity G P HM) BN) as EX.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;try rewrite lifted_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite identity_rename in PHI;try rewrite lifted_rename in PHI.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite inserted_rename in PHE;try rewrite lifted_rename in PHE.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite raw_rename in PHS;try rewrite lifted_rename in PHS.
 pose proof (renaming _ _ Datatypes.S BK) as PBK;cbn [rename_formula] in PBK;try rewrite lifted_rename in PBK.
 pose proof (renaming _ _ Datatypes.S BF) as PBF;cbn [rename_formula] in PBF;try rewrite lifted_rename in PBF.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite certificate_rename.
 unfold certificate;apply (ex_intro _ _ (Var 0));cbn [inst subst_formula subst_term replace_zero];rewrite next_data_subst,parameters_inst,!instantiate_shift_term.
 apply and_intro;[eapply and_left;apply here|].
 apply and_intro;[eapply and_left;eapply and_right;apply here|].
 apply and_intro;[eapply and_right;eapply and_right;apply here|].
 eapply inserted_lift;[relax PHM|relax PHI|relax PHE|relax PHS|relax PBK|relax PBF|eapply and_left;eapply and_right;apply here].
Defined.
End ArithmeticRawSingleLift.
Print Assumptions ArithmeticRawSingleLift.selected_lift.
Print Assumptions ArithmeticRawSingleLift.next_identity.
