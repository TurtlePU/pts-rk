(** Bounded replacement validity: an original scoped base, its literal offset-renaming witness, a depth guard and current scope. This is data for raw construction, not a substitution or reduction totality hypothesis. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticRawSubstitutionStatic ArithmeticOffsetShiftEnvelopes ArithmeticWitnessAssignments.
Module ArithmeticHeadReplacementSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHeadSubstitutionSetup.ArithmeticHeadSubstitutionSetup.
Definition offset P d w v:=ArithmeticOffsetShiftProgram.fact (raw_offset_table P) (Succ (raw_offset_bound P)) Zero d w v.
Lemma offset_rename P d w v f : rename_formula f (offset P d w v)=offset (rename_parameters f P) (rename_term f d) (rename_term f w) (rename_term f v).
Proof. unfold offset;rewrite ArithmeticOffsetShiftProgram.fact_rename;reflexivity. Qed.
Lemma offset_subst P d w v f : subst_formula f (offset P d w v)=offset (subst_parameters f P) (subst_term f d) (subst_term f w) (subst_term f v).
Proof. unfold offset;rewrite ArithmeticOffsetShiftProgram.fact_subst;reflexivity. Qed.
Definition point P n v n0 w d:=And (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n0;w])
 (And (offset P d w v) (And (Le d n) (fact (raw_scope_table P) (Succ (raw_scope_bound P)) Scope [n;v]))).
Definition valid P n v:=exists_block 3 (raw_offset_bound P)
 (point (up_parameters 3 P) (up 3 n) (up 3 v) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded P n v n0 w d : bounded (point P n v n0 w d).
Proof. apply bounded_and;[apply fact_bounded|apply bounded_and;[apply ArithmeticOffsetShiftProgram.fact_bounded|apply bounded_and;[constructor|apply fact_bounded]]]. Qed.
Lemma valid_bounded P n v : bounded (valid P n v).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename P n v n0 w d f : rename_formula f (point P n v n0 w d)=point (rename_parameters f P) (rename_term f n) (rename_term f v) (rename_term f n0) (rename_term f w) (rename_term f d).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename,offset_rename;reflexivity. Qed.
Lemma valid_rename P n v f : rename_formula f (valid P n v)=valid (rename_parameters f P) (rename_term f n) (rename_term f v).
Proof. unfold valid;rewrite block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst P n v n0 w d f : subst_formula f (point P n v n0 w d)=point (subst_parameters f P) (subst_term f n) (subst_term f v) (subst_term f n0) (subst_term f w) (subst_term f d).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst,offset_subst;reflexivity. Qed.
Lemma valid_subst P n v f : subst_formula f (valid P n v)=valid (subst_parameters f P) (subst_term f n) (subst_term f v).
Proof. unfold valid;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition source_to_offset G P (HM:derives G (conditions P)) : derives G (Le (raw_source_bound P) (raw_offset_bound P)).
Proof. eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.carrier_bound|exact (ArithmeticRawSubstitutionStatic.offset_capacity G (raw P) (raw_static G P HM))]. Defined.
Definition introduce G P n v n0 w d (HM:derives G (conditions P))
 (HB:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n0;w]))
 (HR:derives G (offset P d w v)) (HD:derives G (Le d n))
 (HV:derives G (fact (raw_scope_table P) (Succ (raw_scope_bound P)) Scope [n;v])) : derives G (valid P n v).
Proof.
 unfold valid;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun z=>match z with 0=>d|1=>w|_=>n0 end)).
 - intros [|[|[|z]]] Hz;try lia.
   + apply reflects;exact (field_bound G (raw_offset_table P) (Succ (raw_offset_bound P)) Shift [Zero;d;w;v] 1 HR).
   + eapply transitive;[apply reflects;exact (field_bound G (raw_source_table P) (Succ (raw_source_bound P)) Scope [n0;w] 1 HB)|exact (source_to_offset G P HM)].
   + eapply transitive;[apply reflects;exact (field_bound G (raw_source_table P) (Succ (raw_source_bound P)) Scope [n0;w] 0 HB)|exact (source_to_offset G P HM)].
 - rewrite point_subst,parameters_assign,!assign_up;cbn [subst_term];apply and_intro;[exact HB|apply and_intro;[exact HR|apply and_intro;assumption]]. Defined.
Definition current_scope G P n v (HV:derives G (valid P n v)) : derives G (fact (raw_scope_table P) (Succ (raw_scope_bound P)) Scope [n;v]).
Proof.
 unfold valid in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite fact_rename;cbn [map rename_term].
 eapply and_right;eapply and_right;eapply and_right;apply here. Defined.

End ArithmeticHeadReplacementSyntax.
