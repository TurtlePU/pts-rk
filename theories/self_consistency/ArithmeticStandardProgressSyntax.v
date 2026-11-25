(** Bounded progress on the original Standard target code. The result is an actual normal step and counted continuation with exactly one count removed, or literal identity and zero count; the changed source retains its proved envelope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgressBounds ArithmeticNormalStepProgram ArithmeticStandardProgram ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticWitnessAssignments.
Module ArithmeticStandardProgressSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition step_point B D Q n t j u s k:=And (Eq j (Succ k))
 (And (ArithmeticStandardProgressBounds.output B n u s)
 (And (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.Step [n;t;s])
 (ArithmeticStandardProgram.fact (ArithmeticStandardProgressBounds.limit B) D n s k u))).
Definition positive B D Q n t j u:=exists_block 2 (ArithmeticStandardProgressBounds.limit B)
 (step_point (up 2 B) (up 2 D) (up 2 Q) (up 2 n) (up 2 t) (up 2 j) (up 2 u) (Var 1) (Var 0)).
Definition result B D Q n t j u:=Or (And (Eq t u) (Eq j Zero)) (positive B D Q n t j u).
Lemma step_bounded B D Q n t j u s k : bounded (step_point B D Q n t j u s k).
Proof. unfold step_point;apply bounded_and;[constructor|apply bounded_and;[apply ArithmeticStandardProgressBounds.output_bounded|apply bounded_and;[apply ArithmeticNormalStepProgram.fact_bounded|apply ArithmeticStandardProgram.fact_bounded]]]. Qed.
Lemma step_rename B D Q n t j u s k f : rename_formula f (step_point B D Q n t j u s k)=step_point (rename_term f B) (rename_term f D) (rename_term f Q) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u) (rename_term f s) (rename_term f k).
Proof. unfold step_point;cbn [rename_formula rename_term];rewrite ArithmeticStandardProgressBounds.output_rename,ArithmeticNormalStepProgram.fact_rename,ArithmeticStandardProgram.fact_rename,ArithmeticStandardProgressBounds.limit_rename;reflexivity. Qed.
Lemma positive_rename B D Q n t j u f : rename_formula f (positive B D Q n t j u)=positive (rename_term f B) (rename_term f D) (rename_term f Q) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold positive;rewrite block_rename,step_rename,ArithmeticStandardProgressBounds.limit_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma result_rename B D Q n t j u f : rename_formula f (result B D Q n t j u)=result (rename_term f B) (rename_term f D) (rename_term f Q) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold result;cbn [rename_formula rename_term];rewrite positive_rename;reflexivity. Qed.
Lemma step_subst B D Q n t j u s k f : subst_formula f (step_point B D Q n t j u s k)=step_point (subst_term f B) (subst_term f D) (subst_term f Q) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u) (subst_term f s) (subst_term f k).
Proof. unfold step_point;cbn [subst_formula subst_term];rewrite ArithmeticStandardProgressBounds.output_subst,ArithmeticNormalStepProgram.fact_subst,ArithmeticStandardProgram.fact_subst,ArithmeticStandardProgressBounds.limit_subst;reflexivity. Qed.
Lemma positive_subst B D Q n t j u f : subst_formula f (positive B D Q n t j u)=positive (subst_term f B) (subst_term f D) (subst_term f Q) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold positive;rewrite ArithmeticGroundHornSyntax.block_subst,step_subst,ArithmeticStandardProgressBounds.limit_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma result_subst B D Q n t j u f : subst_formula f (result B D Q n t j u)=result (subst_term f B) (subst_term f D) (subst_term f Q) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold result;cbn [subst_formula subst_term];rewrite positive_subst;reflexivity. Qed.

Lemma positive_bounded B D Q n t j u : bounded (positive B D Q n t j u).
Proof. apply exists_bounded,step_bounded. Qed.
Lemma result_bounded B D Q n t j u : bounded (result B D Q n t j u).
Proof. apply bounded_or;[apply bounded_and;constructor|apply positive_bounded]. Qed.
Definition introduce G B D Q n t j u s k (HN:derives G (Le n B)) (HJ:derives G (Le j B)) (HU:derives G (Le u B))
 (HP:derives G (step_point B D Q n t j u s k)) : derives G (positive B D Q n t j u).
Proof.
 assert (BK:derives G (Le k B)) by (apply forget_successor;eapply left_equality;[eapply and_left;exact HP|exact HJ]).
 assert (BS:derives G (Le s (ArithmeticStandardProgressBounds.limit B))) by
 (eapply ArithmeticStandardProgressBounds.result_cover;[exact HN|exact HU|eapply and_left;eapply and_right;exact HP]).
 unfold positive;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>k|_=>s end)).
 - intros [|[|z]] HZ;try lia;[eapply transitive;[exact BK|apply ArithmeticStandardProgressBounds.source_cover]|exact BS].
 - rewrite step_subst,!assign_up;cbn [subst_term];exact HP.
Defined.
Definition stopped G B D Q n t j u (HE:derives G (Eq t u)) (HJ:derives G (Eq j Zero)) : derives G (result B D Q n t j u).
Proof. apply or_left,and_intro;assumption. Defined.
Definition equal_n G B D Q n t j u v (HE:derives G (Eq n v)) (HR:derives G (result B D Q n t j u)) : derives G (result B D Q v t j u).
Proof. pose proof (eq_subst G n v (result (shift_term B) (shift_term D) (shift_term Q) (Var 0) (shift_term t) (shift_term j) (shift_term u))) as H.
 unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.
Definition equal_t G B D Q n t j u v (HE:derives G (Eq t v)) (HR:derives G (result B D Q n t j u)) : derives G (result B D Q n v j u).
Proof. pose proof (eq_subst G t v (result (shift_term B) (shift_term D) (shift_term Q) (shift_term n) (Var 0) (shift_term j) (shift_term u))) as H.
 unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.
Definition equal_j G B D Q n t j u v (HE:derives G (Eq j v)) (HR:derives G (result B D Q n t j u)) : derives G (result B D Q n t v u).
Proof. pose proof (eq_subst G j v (result (shift_term B) (shift_term D) (shift_term Q) (shift_term n) (shift_term t) (Var 0) (shift_term u))) as H.
 unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.
Definition equal_u G B D Q n t j u v (HE:derives G (Eq u v)) (HR:derives G (result B D Q n t j u)) : derives G (result B D Q n t j v).
Proof. pose proof (eq_subst G u v (result (shift_term B) (shift_term D) (shift_term Q) (shift_term n) (shift_term t) (shift_term j) (Var 0))) as H.
 unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.
Definition transport G B D Q n t j u a b c d (HN:derives G (Eq n a)) (HT:derives G (Eq t b)) (HJ:derives G (Eq j c)) (HU:derives G (Eq u d))
 (HR:derives G (result B D Q n t j u)) : derives G (result B D Q a b c d).
Proof. eapply equal_u;[exact HU|eapply equal_j;[exact HJ|eapply equal_t;[exact HT|eapply equal_n;[exact HN|exact HR]]]]. Defined.
Definition point B N S D Q u n t j:=Imp (ArithmeticStandardProgram.fact B S n t j u)
 (Imp (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;u]) (result B D Q n t j u)).
Definition at_code B N S D Q u:=alls 3 B (point (up 3 B) (up 3 N) (up 3 S) (up 3 D) (up 3 Q) (up 3 u) (Var 2) (Var 1) (Var 0)).
Definition property B N S D Q:=at_code (shift_term B) (shift_term N) (shift_term S) (shift_term D) (shift_term Q) (Var 0).
Lemma point_bounded B N S D Q u n t j : bounded (point B N S D Q u n t j).
Proof. apply bounded_imp;[apply ArithmeticStandardProgram.fact_bounded|apply bounded_imp;[apply ArithmeticNormalizedFacts.fact_bounded|apply result_bounded]]. Qed.
Lemma at_bounded B N S D Q u : bounded (at_code B N S D Q u).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename B N S D Q u n t j f : rename_formula f (point B N S D Q u n t j)=point (rename_term f B) (rename_term f N) (rename_term f S) (rename_term f D) (rename_term f Q) (rename_term f u) (rename_term f n) (rename_term f t) (rename_term f j).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticStandardProgram.fact_rename,ArithmeticNormalizedFacts.fact_rename,result_rename;reflexivity. Qed.
Lemma at_rename B N S D Q u f : rename_formula f (at_code B N S D Q u)=at_code (rename_term f B) (rename_term f N) (rename_term f S) (rename_term f D) (rename_term f Q) (rename_term f u).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst B N S D Q u n t j f : subst_formula f (point B N S D Q u n t j)=point (subst_term f B) (subst_term f N) (subst_term f S) (subst_term f D) (subst_term f Q) (subst_term f u) (subst_term f n) (subst_term f t) (subst_term f j).
Proof. unfold point;cbn [subst_formula];unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticStandardProgram.fact_subst,ArithmeticCheckerFacts.fact_subst,result_subst;reflexivity. Qed.
Lemma at_subst B N S D Q u f : subst_formula f (at_code B N S D Q u)=at_code (subst_term f B) (subst_term f N) (subst_term f S) (subst_term f D) (subst_term f Q) (subst_term f u).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.

Lemma property_inst B N S D Q u : inst u (property B N S D Q)=at_code B N S D Q u.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B N S D Q f : rename_formula (lift_rename f) (property B N S D Q)=property (rename_term f B) (rename_term f N) (rename_term f S) (rename_term f D) (rename_term f Q).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B N S D Q : past (property B N S D Q)=before (property (shift_term B) (shift_term N) (shift_term S) (shift_term D) (shift_term Q)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition field G B S n t j u i (HF:derives G (ArithmeticStandardProgram.fact B S n t j u)) : derives G (Le (nth i [n;t;j;u] Zero) B).
Proof. apply reflects;exact (field_bound G S (Succ B) Context [n;t;j;u] i HF). Defined.
Definition use_at G B N S D Q u n t j (HA:derives G (at_code B N S D Q u))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j u))
 (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;u])) : derives G (result B D Q n t j u).
Proof.
 pose (values:=fun z=>match z with 0=>j|1=>t|_=>n end).
 assert (HB:forall z,z<3->derives G (Le (values z) B)).
 { intros [|[|[|z]]] Hz;try lia;unfold values;first [exact (field G B S n t j u 2 HF)|exact (field G B S n t j u 1 HF)|exact (field G B S n t j u 0 HF)]. }
 pose proof (assigned 3 G B _ values HB HA) as H;rewrite point_subst,!assign_up in H;exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HN).
Defined.
Definition prior_value G B N S D Q u v (HP:derives G (before (property B N S D Q) u)) (HV:derives G (Le (Succ v) u)) : derives G (at_code B N S D Q v).
Proof. pose proof (use_row G _ u v HP HV) as H;rewrite property_inst in H;exact H. Defined.

End ArithmeticStandardProgressSyntax.
