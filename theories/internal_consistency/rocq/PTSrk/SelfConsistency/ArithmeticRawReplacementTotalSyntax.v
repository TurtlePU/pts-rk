(** The bounded source-code invariant constructs both literal raw replacement and original output Scope. Its environment premises are actual base/lifted scope and the existing iterated representation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementProgram ArithmeticRawSubstitutionBounds ArithmeticIteratedEnvironmentSyntax.
Module ArithmeticRawReplacementTotalSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup.
Definition source P n t:=ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Scope [n;t].
Lemma source_rename P n t f : rename_formula f (source P n t)=source (rename_parameters f P) (rename_term f n) (rename_term f t).
Proof. unfold source;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma source_subst P n t f : subst_formula f (source P n t)=source (subst_parameters f P) (subst_term f n) (subst_term f t).
Proof. unfold source;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma source_bounded P n t : bounded (source P n t).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition base_scoped P n k E:=ArithmeticIteratedEnvironmentSyntax.source_scoped (environments P) n k E.
Lemma base_scoped_rename P n k E f : rename_formula f (base_scoped P n k E)=base_scoped (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold base_scoped;rewrite ArithmeticIteratedEnvironmentSyntax.source_scoped_rename;reflexivity. Qed.
Lemma base_scoped_subst P n k E f : subst_formula f (base_scoped P n k E)=base_scoped (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold base_scoped;rewrite ArithmeticIteratedEnvironmentSyntax.source_scoped_subst;reflexivity. Qed.
Lemma base_scoped_bounded P n k E : bounded (base_scoped P n k E).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition represented P d E L:=ArithmeticIteratedEnvironmentSyntax.represented (environments P) d E L.
Lemma represented_rename P d E L f : rename_formula f (represented P d E L)=represented (rename_parameters f P) (rename_term f d) (rename_term f E) (rename_term f L).
Proof. unfold represented;rewrite ArithmeticIteratedEnvironmentSyntax.represented_rename;reflexivity. Qed.
Lemma represented_subst P d E L f : subst_formula f (represented P d E L)=represented (subst_parameters f P) (subst_term f d) (subst_term f E) (subst_term f L).
Proof. unfold represented;rewrite ArithmeticIteratedEnvironmentSyntax.represented_subst;reflexivity. Qed.
Lemma represented_bounded P d E L : bounded (represented P d E L).
Proof. apply ArithmeticIteratedEnvironmentSyntax.represented_bounded. Qed.
Definition lifted_scoped P n k L:=ArithmeticIteratedEnvironmentSyntax.scoped (environments P) n k L.
Lemma lifted_scoped_rename P n k L f : rename_formula f (lifted_scoped P n k L)=lifted_scoped (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f L).
Proof. unfold lifted_scoped;rewrite ArithmeticIteratedEnvironmentSyntax.scoped_rename;reflexivity. Qed.
Lemma lifted_scoped_subst P n k L f : subst_formula f (lifted_scoped P n k L)=lifted_scoped (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f L).
Proof. unfold lifted_scoped;rewrite ArithmeticIteratedEnvironmentSyntax.scoped_subst;reflexivity. Qed.
Lemma lifted_scoped_bounded P n k L : bounded (lifted_scoped P n k L).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition output P n L t v:=ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (bound P)) ArithmeticRawReplacementProgram.Replace [n;L;t;v].
Lemma output_rename P n L t v f : rename_formula f (output P n L t v)=output (rename_parameters f P) (rename_term f n) (rename_term f L) (rename_term f t) (rename_term f v).
Proof. unfold output;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [rename_term];rewrite bound_rename;reflexivity. Qed.
Lemma output_subst P n L t v f : subst_formula f (output P n L t v)=output (subst_parameters f P) (subst_term f n) (subst_term f L) (subst_term f t) (subst_term f v).
Proof. unfold output;rewrite ArithmeticRawReplacementProgram.fact_subst;cbn [subst_term];rewrite bound_subst;reflexivity. Qed.
Lemma output_bounded P n L t v : bounded (output P n L t v).
Proof. apply ArithmeticRawReplacementProgram.fact_bounded. Qed.
Definition scoped P n v:=ArithmeticCheckerFacts.fact (syntax_table P) (Succ (bound P)) Scope [n;v].
Lemma scoped_rename P n v f : rename_formula f (scoped P n v)=scoped (rename_parameters f P) (rename_term f n) (rename_term f v).
Proof. unfold scoped;rewrite ArithmeticCheckerFacts.fact_rename;cbn [rename_term];rewrite bound_rename;reflexivity. Qed.
Lemma scoped_subst P n v f : subst_formula f (scoped P n v)=scoped (subst_parameters f P) (subst_term f n) (subst_term f v).
Proof. unfold scoped;rewrite ArithmeticCheckerFacts.fact_subst;cbn [subst_term];rewrite bound_subst;reflexivity. Qed.
Lemma scoped_bounded P n v : bounded (scoped P n v).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition power P m t:=ArithmeticRawSubstitutionBounds.exponent (environment_bound P) m t.
Lemma power_rename P m t f : rename_term f (power P m t)=power (rename_parameters f P) (rename_term f m) (rename_term f t).
Proof. unfold power;rewrite ArithmeticRawSubstitutionBounds.exponent_rename;reflexivity. Qed.
Lemma power_subst P m t f : subst_term f (power P m t)=power (subst_parameters f P) (subst_term f m) (subst_term f t).
Proof. unfold power;rewrite ArithmeticRawSubstitutionBounds.exponent_subst;reflexivity. Qed.
Definition certificate P m n L t:=BEx (Exp (power P m t))
 (And (envelope (power (rename_parameters Datatypes.S P) (shift_term m) (shift_term t)) (Var 0))
 (And (output (rename_parameters Datatypes.S P) (shift_term n) (shift_term L) (shift_term t) (Var 0))
 (scoped (rename_parameters Datatypes.S P) (shift_term n) (Var 0)))).
Lemma certificate_bounded P m n L t : bounded (certificate P m n L t).
Proof. apply bounded_ex,bounded_and;[constructor|apply bounded_and;[apply output_bounded|apply scoped_bounded]]. Qed.
Lemma certificate_rename P m n L t f : rename_formula f (certificate P m n L t)=certificate (rename_parameters f P) (rename_term f m) (rename_term f n) (rename_term f L) (rename_term f t).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite envelope_rename,output_rename,scoped_rename,!power_rename,!rename_shift,!parameters_shift;reflexivity. Qed.
Lemma certificate_subst P m n L t f : subst_formula f (certificate P m n L t)=certificate (subst_parameters f P) (subst_term f m) (subst_term f n) (subst_term f L) (subst_term f t).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite ArithmeticNaturalTotality.envelope_subst,output_subst,scoped_subst,!power_subst,!lift_shift,!parameters_lift;reflexivity. Qed.
Definition introduce G P m n L t v (HV:derives G (envelope (power P m t) v))
 (HO:derives G (output P n L t v)) (HS:derives G (scoped P n v)) : derives G (certificate P m n L t).
Proof.
 apply (ex_intro _ _ v);cbn [inst subst_formula subst_term replace_zero].
 rewrite ArithmeticNaturalTotality.envelope_subst,output_subst,scoped_subst,!power_subst,!parameters_inst,!instantiate_shift_term.
 apply and_intro;[eapply transitive;[apply extend_right|exact HV]|apply and_intro;[exact HV|apply and_intro;assumption]].
Defined.
Definition point P t n k E d L:=Imp (base_scoped P n k E)
 (Imp (source P (Add k d) t) (Imp (represented P d E L)
 (Imp (lifted_scoped P (Add n d) (Add k d) L) (certificate P (Add k d) (Add n d) L t)))).
Definition at_code P t:=alls 5 (quantifier_bound P)
 (point (up_parameters 5 P) (up 5 t) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P t n k E d L : bounded (point P t n k E d L).
Proof. unfold point;apply bounded_imp;[apply base_scoped_bounded|apply bounded_imp;[apply source_bounded|apply bounded_imp;[apply represented_bounded|apply bounded_imp;[apply lifted_scoped_bounded|apply certificate_bounded]]]]. Qed.
Lemma point_rename P t n k E d L f : rename_formula f (point P t n k E d L)=point (rename_parameters f P) (rename_term f t) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f d) (rename_term f L).
Proof. unfold point;cbn [rename_formula];rewrite base_scoped_rename,source_rename,represented_rename,lifted_scoped_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst P t n k E d L f : subst_formula f (point P t n k E d L)=point (subst_parameters f P) (subst_term f t) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f d) (subst_term f L).
Proof. unfold point;cbn [subst_formula];rewrite base_scoped_subst,source_subst,represented_subst,lifted_scoped_subst,certificate_subst;reflexivity. Qed.
Lemma at_bounded P t : bounded (at_code P t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename P t f : rename_formula f (at_code P t)=at_code (rename_parameters f P) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename,quantifier_bound_rename;reflexivity. Qed.
Lemma at_subst P t f : subst_formula f (at_code P t)=at_code (subst_parameters f P) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up,quantifier_bound_subst;reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as D;rewrite property_inst in D;exact D. Defined.

End ArithmeticRawReplacementTotalSyntax.
