(** Fixed actual models for agreement of raw replacement with ORIGINAL single substitution. No agreement or operation law is a premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticElementaryIdentityExport ArithmeticVariableListBounds ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleSetup ArithmeticModelCarrier ArithmeticHereditaryCarrier ArithmeticSharedEnvironmentAgreement ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupTotalSyntax ArithmeticVariableLookup ArithmeticEnvironmentLookupFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticRawSingleOperations.
Module ArithmeticRawSingleSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Import ArithmeticRawSingleSetup.ArithmeticRawSingleSetup.
Import ArithmeticRawSingleOperations.ArithmeticRawSingleOperations.
Definition point P t n k I E u v x:=Imp (Le k n) (Imp (identity P n I) (Imp (scoped P n I) (Imp (inserted P k I E) (Imp (lookup P E k u) (Imp (input P Scope [Succ n;t]) (Imp (input P Substitute [k;u;t;v]) (Imp (raw P ArithmeticRawReplacementProgram.Replace [n;E;t;x]) (Eq x v)))))))).
Definition at_code P t:=alls 7 (env_bound P) (point (up_parameters 7 P) (up 7 t) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P t n k I E u v x : bounded (point P t n k I E u v x).
Proof. unfold point,identity,scoped,inserted,lookup,input,raw,environment;repeat first [apply bounded_imp | apply ArithmeticCheckerFacts.fact_bounded | apply ArithmeticEnvironmentInsertionProgram.fact_bounded | constructor]. Qed.
Lemma at_bounded P t : bounded (at_code P t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P t n k I E u v x rho : rename_formula rho (point P t n k I E u v x)=point (rename_parameters rho P) (rename_term rho t) (rename_term rho n) (rename_term rho k) (rename_term rho I) (rename_term rho E) (rename_term rho u) (rename_term rho v) (rename_term rho x).
Proof. unfold point;cbn [rename_formula];rewrite identity_rename,scoped_rename,inserted_rename,lookup_rename,!input_rename,raw_rename;reflexivity. Qed.
Lemma point_subst P t n k I E u v x rho : subst_formula rho (point P t n k I E u v x)=point (subst_parameters rho P) (subst_term rho t) (subst_term rho n) (subst_term rho k) (subst_term rho I) (subst_term rho E) (subst_term rho u) (subst_term rho v) (subst_term rho x).
Proof. unfold point;cbn [subst_formula];rewrite identity_subst,scoped_subst,inserted_subst,lookup_subst,!input_subst,raw_subst;reflexivity. Qed.
Lemma at_rename P t rho : rename_formula rho (at_code P t)=at_code (rename_parameters rho P) (rename_term rho t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;reflexivity. Qed.
Lemma at_subst P t rho : subst_formula rho (at_code P t)=at_code (subst_parameters rho P) (subst_term rho t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P rho : rename_formula (lift_rename rho) (property P)=property (rename_parameters rho P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P t n k I E u v x (HM:derives G (conditions P)) (HP:derives G (at_code P t))
 (HK:derives G (Le k n))
 (HI:derives G (identity P n I))
 (HC:derives G (scoped P n I))
 (HE:derives G (inserted P k I E))
 (HG:derives G (lookup P E k u))
 (HS:derives G (input P Scope [Succ n;t]))
 (HD:derives G (input P Substitute [k;u;t;v]))
 (HR:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;t;x])) : derives G (Eq x v).
Proof.
 assert (Bn:derives G (Le n (env_bound P))) by (exact (environment_field G P ArithmeticHereditaryProgram.Identity [n;I] 0 HI)).
 assert (BI:derives G (Le I (env_bound P))) by (exact (environment_field G P ArithmeticHereditaryProgram.Identity [n;I] 1 HI)).
 assert (Bk:derives G (Le k (env_bound P))) by (eapply transitive;[exact (input_field G P Substitute [k;u;t;v] 0 HD)|exact (input_inclusion G P HM)]).
 assert (Bu:derives G (Le u (env_bound P))) by (eapply transitive;[exact (input_field G P Substitute [k;u;t;v] 1 HD)|exact (input_inclusion G P HM)]).
 assert (Bv:derives G (Le v (env_bound P))) by (eapply transitive;[exact (input_field G P Substitute [k;u;t;v] 3 HD)|exact (input_inclusion G P HM)]).
 assert (BE:derives G (Le E (env_bound P))) by (eapply transitive;[exact (raw_field G P ArithmeticRawReplacementProgram.Replace [n;E;t;x] 1 HR)|exact (raw_inclusion G P HM)]).
 assert (Bx:derives G (Le x (env_bound P))) by (eapply transitive;[exact (raw_field G P ArithmeticRawReplacementProgram.Replace [n;E;t;x] 3 HR)|exact (raw_inclusion G P HM)]).
 pose proof (assigned 7 G (env_bound P) _ (fun z=>match z with 0=>x|1=>v|2=>u|3=>E|4=>I|5=>k|_=>n end)
 ltac:(intros [|[|[|[|[|[|[|z]]]]]]] Hz;try lia;assumption) HP) as H.
 rewrite point_subst,parameters_assign,!assign_up in H;cbn [subst_term] in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HK) HI) HC) HE) HG) HS) HD) HR).
Defined.
End ArithmeticRawSingleSyntax.
