(** A bounded Normal-or-Step conclusion with an explicit successor envelope. Source-code induction quantifies only the original scoped context; positivity retains the literal normal-step fact. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalChoiceBounds ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalStepProgram.
Module ArithmeticNormalChoiceSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalChoiceBounds.ArithmeticNormalChoiceBounds.
Definition selected B Q n t u:=And (envelope (power B n t) u) (ArithmeticNormalStepProgram.fact (limit B) Q ArithmeticNormalStepProgram.Step [n;t;u]).
Lemma selected_rename B Q n t u f : rename_formula f (selected B Q n t u)=selected (rename_term f B) (rename_term f Q) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold selected;cbn [rename_formula];rewrite envelope_rename,ArithmeticNormalStepProgram.fact_rename,power_rename,limit_rename;reflexivity. Qed.
Lemma selected_subst B Q n t u f : subst_formula f (selected B Q n t u)=selected (subst_term f B) (subst_term f Q) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold selected;cbn [subst_formula];rewrite ArithmeticNaturalTotality.envelope_subst,ArithmeticNormalStepProgram.fact_subst,power_subst,limit_subst;reflexivity. Qed.
Definition positive B Q n t:=BEx (Exp (power B n t)) (selected (shift_term B) (shift_term Q) (shift_term n) (shift_term t) (Var 0)).
Definition result B N Q n t:=Or (ArithmeticNormalizedFacts.fact N (Succ (limit B)) ArithmeticNormalizedProgram.Normal [n;t]) (positive B Q n t).
Lemma positive_rename B Q n t f : rename_formula f (positive B Q n t)=positive (rename_term f B) (rename_term f Q) (rename_term f n) (rename_term f t).
Proof. unfold positive,BEx;cbn [rename_formula rename_term];rewrite selected_rename,!rename_shift;rewrite ?power_rename;reflexivity. Qed.
Lemma result_rename B N Q n t f : rename_formula f (result B N Q n t)=result (rename_term f B) (rename_term f N) (rename_term f Q) (rename_term f n) (rename_term f t).
Proof. unfold result;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename,positive_rename;cbn [rename_term];rewrite limit_rename;reflexivity. Qed.
Lemma positive_subst B Q n t f : subst_formula f (positive B Q n t)=positive (subst_term f B) (subst_term f Q) (subst_term f n) (subst_term f t).
Proof. unfold positive,BEx;cbn [subst_formula subst_term];rewrite selected_subst,!lift_shift;rewrite ?power_subst;reflexivity. Qed.
Lemma result_subst B N Q n t f : subst_formula f (result B N Q n t)=result (subst_term f B) (subst_term f N) (subst_term f Q) (subst_term f n) (subst_term f t).
Proof. unfold result;cbn [subst_formula];unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst,positive_subst;cbn [subst_term];rewrite limit_subst;reflexivity. Qed.
Lemma selected_bounded B Q n t u : bounded (selected B Q n t u).
Proof. apply bounded_and;[constructor|apply ArithmeticNormalStepProgram.fact_bounded]. Qed.
Lemma positive_bounded B Q n t : bounded (positive B Q n t).
Proof. apply bounded_ex,selected_bounded. Qed.
Lemma result_bounded B N Q n t : bounded (result B N Q n t).
Proof. apply bounded_or;[apply ArithmeticNormalizedFacts.fact_bounded|apply positive_bounded]. Qed.
Definition introduce_normal G B N Q n t (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ (limit B)) ArithmeticNormalizedProgram.Normal [n;t])) : derives G (result B N Q n t).
Proof. apply or_left;exact HN. Defined.
Definition introduce_step G B N Q n t u (HS:derives G (selected B Q n t u)) : derives G (result B N Q n t).
Proof. apply or_right;unfold positive;apply (ex_intro _ _ u);cbn [inst subst_formula subst_term replace_zero];rewrite selected_subst,!instantiate_shift_term;apply and_intro;[eapply transitive;[apply extend_right|eapply and_left;exact HS]|exact HS]. Defined.
Definition equal_n G B N Q n t v (HE:derives G (Eq n v)) (HR:derives G (result B N Q n t)) : derives G (result B N Q v t).
Proof. pose proof (eq_subst G n v (result (shift_term B) (shift_term N) (shift_term Q) (Var 0) (shift_term t))) as H;unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.
Definition equal_t G B N Q n t v (HE:derives G (Eq t v)) (HR:derives G (result B N Q n t)) : derives G (result B N Q n v).
Proof. pose proof (eq_subst G t v (result (shift_term B) (shift_term N) (shift_term Q) (shift_term n) (Var 0))) as H;unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.
Definition transport G B N Q n t a b (HN:derives G (Eq n a)) (HT:derives G (Eq t b)) (HR:derives G (result B N Q n t)) : derives G (result B N Q a b).
Proof. eapply equal_t;[exact HT|eapply equal_n;[exact HN|exact HR]]. Defined.
Definition point B R N Q t n:=Imp (fact R (Succ B) Scope [n;t]) (result B N Q n t).
Definition at_code B R N Q t:=alls 1 B (point (up 1 B) (up 1 R) (up 1 N) (up 1 Q) (up 1 t) (Var 0)).
Definition property B R N Q:=at_code (shift_term B) (shift_term R) (shift_term N) (shift_term Q) (Var 0).
Lemma point_bounded B R N Q t n : bounded (point B R N Q t n).
Proof. apply bounded_imp;[apply fact_bounded|apply result_bounded]. Qed.
Lemma at_bounded B R N Q t : bounded (at_code B R N Q t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename B R N Q t n f : rename_formula f (point B R N Q t n)=point (rename_term f B) (rename_term f R) (rename_term f N) (rename_term f Q) (rename_term f t) (rename_term f n).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,result_rename;reflexivity. Qed.
Lemma at_rename B R N Q t f : rename_formula f (at_code B R N Q t)=at_code (rename_term f B) (rename_term f R) (rename_term f N) (rename_term f Q) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma point_subst B R N Q t n f : subst_formula f (point B R N Q t n)=point (subst_term f B) (subst_term f R) (subst_term f N) (subst_term f Q) (subst_term f t) (subst_term f n).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,result_subst;reflexivity. Qed.
Lemma at_subst B R N Q t f : subst_formula f (at_code B R N Q t)=at_code (subst_term f B) (subst_term f R) (subst_term f N) (subst_term f Q) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst B R N Q t : inst t (property B R N Q)=at_code B R N Q t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R N Q f : rename_formula (lift_rename f) (property B R N Q)=property (rename_term f B) (rename_term f R) (rename_term f N) (rename_term f Q).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R N Q : past (property B R N Q)=before (property (shift_term B) (shift_term R) (shift_term N) (shift_term Q)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G B R N Q t n (HA:derives G (at_code B R N Q t)) (HS:derives G (fact R (Succ B) Scope [n;t])) : derives G (result B N Q n t).
Proof.
 pose (a:=fun _ : nat=>n).
 assert (HB:forall i,i<1->derives G (Le (a i) B)) by (intros;apply reflects;exact (field_bound G R (Succ B) Scope [n;t] 0 HS)).
 pose proof (assigned 1 G B _ a HB HA) as H;rewrite point_subst,!assign_up in H;exact (imp_elim _ _ _ H HS).
Defined.
Definition prior_value G B R N Q t a (HP:derives G (before (property B R N Q) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code B R N Q a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.

End ArithmeticNormalChoiceSyntax.
