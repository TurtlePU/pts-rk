(** Bounded source induction for literal raw substitution. Offset facts and original Scope guard binder replacement witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup.
Module ArithmeticRawSubstitutionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup.
Definition source P n t:=fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t].
Definition scoped P n v:=fact (scope_table P) (Succ (scope_bound P)) Scope [n;v].
Definition renamed P d v:=ArithmeticOffsetShiftCoherenceSetup.renamed (coherence P) Zero d (replacement P) v.
Definition output P k v t u:=fact (target_table P) (Succ (target_bound P)) Substitute [k;v;t;u].
Definition power P n t:=ArithmeticRawSubstitutionBounds.exponent (offset_bound P) n t.
Lemma source_rename P n t f : rename_formula f (source P n t)=source (rename_parameters f P) (rename_term f n) (rename_term f t).
Proof. unfold source;rewrite fact_rename;reflexivity. Qed.
Lemma source_subst P n t f : subst_formula f (source P n t)=source (subst_parameters f P) (subst_term f n) (subst_term f t).
Proof. unfold source;rewrite fact_subst;reflexivity. Qed.
Lemma scoped_rename P n v f : rename_formula f (scoped P n v)=scoped (rename_parameters f P) (rename_term f n) (rename_term f v).
Proof. unfold scoped;rewrite fact_rename;reflexivity. Qed.
Lemma scoped_subst P n v f : subst_formula f (scoped P n v)=scoped (subst_parameters f P) (subst_term f n) (subst_term f v).
Proof. unfold scoped;rewrite fact_subst;reflexivity. Qed.
Lemma renamed_rename P d v f : rename_formula f (renamed P d v)=renamed (rename_parameters f P) (rename_term f d) (rename_term f v).
Proof. unfold renamed;rewrite ArithmeticOffsetShiftCoherenceSetup.renamed_rename,coherence_rename;reflexivity. Qed.
Lemma renamed_subst P d v f : subst_formula f (renamed P d v)=renamed (subst_parameters f P) (subst_term f d) (subst_term f v).
Proof. unfold renamed;rewrite ArithmeticOffsetShiftCoherenceSetup.renamed_subst,coherence_subst;reflexivity. Qed.
Lemma output_rename P k v t u f : rename_formula f (output P k v t u)=output (rename_parameters f P) (rename_term f k) (rename_term f v) (rename_term f t) (rename_term f u).
Proof. unfold output;rewrite fact_rename;reflexivity. Qed.
Lemma output_subst P k v t u f : subst_formula f (output P k v t u)=output (subst_parameters f P) (subst_term f k) (subst_term f v) (subst_term f t) (subst_term f u).
Proof. unfold output;rewrite fact_subst;reflexivity. Qed.
Lemma power_rename P n t f : rename_term f (power P n t)=power (rename_parameters f P) (rename_term f n) (rename_term f t).
Proof. unfold power;rewrite ArithmeticRawSubstitutionBounds.exponent_rename;reflexivity. Qed.
Lemma power_subst P n t f : subst_term f (power P n t)=power (subst_parameters f P) (subst_term f n) (subst_term f t).
Proof. unfold power;rewrite ArithmeticRawSubstitutionBounds.exponent_subst;reflexivity. Qed.
Definition certificate P n k v t:=BEx (Exp (power P n t))
 (And (envelope (power (rename_parameters Datatypes.S P) (shift_term n) (shift_term t)) (Var 0))
 (output (rename_parameters Datatypes.S P) (shift_term k) (shift_term v) (shift_term t) (Var 0))).
Lemma certificate_bounded P n k v t : bounded (certificate P n k v t).
Proof. apply bounded_ex,bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma certificate_rename P n k v t f : rename_formula f (certificate P n k v t)=certificate (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f v) (rename_term f t).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite ?envelope_rename,?output_rename,?rename_shift,?parameters_shift;cbn [rename_term lift_rename];rewrite !power_rename,?rename_shift,?parameters_shift;reflexivity. Qed.
Lemma certificate_subst P n k v t f : subst_formula f (certificate P n k v t)=certificate (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f v) (subst_term f t).
Proof.
 unfold certificate,BEx;cbn [subst_formula subst_term];rewrite ?ArithmeticNaturalTotality.envelope_subst,?output_subst,?lift_shift,?parameters_lift;
 cbn [subst_term lift_subst];rewrite !power_subst,?lift_shift,?parameters_lift;reflexivity.
Qed.
Definition introduce G P n k v t u (HE:derives G (envelope (power P n t) u)) (HF:derives G (output P k v t u)) : derives G (certificate P n k v t).
Proof.
 apply (ex_intro _ _ u);cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticNaturalTotality.envelope_subst,output_subst,!power_subst,!parameters_inst,!instantiate_shift_term.
 apply and_intro;[eapply transitive;[apply extend_right|exact HE]|apply and_intro;assumption]. Defined.
Definition input_equal G P n k v t s (E:derives G (Eq t s)) (H:derives G (certificate P n k v t)) : derives G (certificate P n k v s).
Proof. pose proof (eq_subst G t s (certificate (rename_parameters Datatypes.S P) (shift_term n) (shift_term k) (shift_term v) (Var 0))) as D.
 unfold inst in D;rewrite !certificate_subst,!parameters_inst,!instantiate_shift_term in D;exact (D E H). Defined.
Definition point P t n k d v:=Imp (Le k n) (Imp (Le d n) (Imp (source P n t) (Imp (scoped P n v) (Imp (renamed P d v) (certificate P n k v t))))).
Definition at_code P t:=alls 4 (offset_bound P) (point (up_parameters 4 P) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P t n k d v : bounded (point P t n k d v).
Proof. unfold point;apply bounded_imp;[constructor|apply bounded_imp;[constructor|]].
 apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply certificate_bounded]]]. Qed.
Lemma at_bounded P t : bounded (at_code P t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P t n k d v f : rename_formula f (point P t n k d v)=point (rename_parameters f P) (rename_term f t) (rename_term f n) (rename_term f k) (rename_term f d) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite source_rename,scoped_rename,renamed_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst P t n k d v f : subst_formula f (point P t n k d v)=point (subst_parameters f P) (subst_term f t) (subst_term f n) (subst_term f k) (subst_term f d) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite source_subst,scoped_subst,renamed_subst,certificate_subst;reflexivity. Qed.
Lemma at_rename P t f : rename_formula f (at_code P t)=at_code (rename_parameters f P) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P t f : subst_formula f (at_code P t)=at_code (subst_parameters f P) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.

End ArithmeticRawSubstitutionSyntax.
