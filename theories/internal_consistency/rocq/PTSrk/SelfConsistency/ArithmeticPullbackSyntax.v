(** The common bounded quantitative pullback result: one actual normal step from the original source, a Standard continuation to the changed target, and the certified target-node count budget. All branches share one fixed carrier and envelope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackBounds ArithmeticPositivePullbackSyntax.
Module ArithmeticPullbackSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition point B Q S n t u v z j s:=ArithmeticPositivePullbackSyntax.point (ArithmeticPullbackBounds.seed B) (ArithmeticPullbackBounds.limit B) Q S n t u v z j s.
Definition result B Q S n t u v z j:=ArithmeticPositivePullbackSyntax.result (ArithmeticPullbackBounds.seed B) (ArithmeticPullbackBounds.limit B) Q S n t u v z j.
Lemma point_rename B Q S n t u v z j s f : rename_formula f (point B Q S n t u v z j s)=point (rename_term f B) (rename_term f Q) (rename_term f S) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f v) (rename_term f z) (rename_term f j) (rename_term f s).
Proof. unfold point;rewrite ArithmeticPositivePullbackSyntax.point_rename,ArithmeticPullbackBounds.seed_rename,ArithmeticPullbackBounds.limit_rename;reflexivity. Qed.
Lemma point_subst B Q S n t u v z j s f : subst_formula f (point B Q S n t u v z j s)=point (subst_term f B) (subst_term f Q) (subst_term f S) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f v) (subst_term f z) (subst_term f j) (subst_term f s).
Proof. unfold point;rewrite ArithmeticPositivePullbackSyntax.point_subst,ArithmeticPullbackBounds.seed_subst,ArithmeticPullbackBounds.limit_subst;reflexivity. Qed.
Lemma point_bounded B Q S n t u v z j s : bounded (point B Q S n t u v z j s).
Proof. apply ArithmeticPositivePullbackSyntax.point_bounded. Qed.
Lemma result_rename B Q S n t u v z j f : rename_formula f (result B Q S n t u v z j)=result (rename_term f B) (rename_term f Q) (rename_term f S) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f v) (rename_term f z) (rename_term f j).
Proof. unfold result;rewrite ArithmeticPositivePullbackSyntax.result_rename,ArithmeticPullbackBounds.seed_rename,ArithmeticPullbackBounds.limit_rename;reflexivity. Qed.
Lemma result_subst B Q S n t u v z j f : subst_formula f (result B Q S n t u v z j)=result (subst_term f B) (subst_term f Q) (subst_term f S) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f v) (subst_term f z) (subst_term f j).
Proof. unfold result;rewrite ArithmeticPositivePullbackSyntax.result_subst,ArithmeticPullbackBounds.seed_subst,ArithmeticPullbackBounds.limit_subst;reflexivity. Qed.
Lemma result_bounded B Q S n t u v z j : bounded (result B Q S n t u v z j).
Proof. apply ArithmeticPositivePullbackSyntax.result_bounded. Qed.
Lemma result_expanded B Q S n t u v z j : result B Q S n t u v z j=
 BEx (ArithmeticPullbackBounds.limit B)
 (point (shift_term B) (shift_term Q) (shift_term S) (shift_term n) (shift_term t) (shift_term u) (shift_term v) (shift_term z) (shift_term j) (Var 0)).
Proof. unfold result,ArithmeticPositivePullbackSyntax.result,point,shift_term;rewrite ArithmeticPullbackBounds.seed_rename,ArithmeticPullbackBounds.limit_rename;reflexivity. Qed.

Definition introduce G B Q S n t u v z j s (HP:derives G (point B Q S n t u v z j s)) : derives G (result B Q S n t u v z j).
Proof. eapply ArithmeticPositivePullbackSyntax.introduce;[apply reflects;exact (field_bound G Q (Succ (ArithmeticPullbackBounds.limit B)) Context [n;t;s] 2 (and_left _ _ _ (and_right _ _ _ HP)))|exact HP]. Defined.
Definition enlarge_seed G A B C Q S n t u v z j (HB:derives G (Le A B))
 (HP:derives G (ArithmeticPositivePullbackSyntax.result A C Q S n t u v z j)) :
 derives G (ArithmeticPositivePullbackSyntax.result B C Q S n t u v z j).
Proof.
 pose proof (renaming _ _ Datatypes.S HB) as PB.
 unfold ArithmeticPositivePullbackSyntax.result in HP;eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite ArithmeticPositivePullbackSyntax.result_rename.
 eapply (ArithmeticPositivePullbackSyntax.introduce _ _ _ _ _ _ _ _ _ _ _ (Var 0));[eapply and_left;apply here|].
 unfold ArithmeticPositivePullbackSyntax.point;apply and_intro;[|eapply and_right;eapply and_right;apply here].
 eapply ArithmeticPullbackBounds.enlarge_output;[apply under;exact PB|eapply and_left;eapply and_right;apply here].
Defined.
Definition from_positive G B Q S n t u v z j
 (HP:derives G (ArithmeticPositivePullbackSyntax.result B (ArithmeticPullbackBounds.limit B) Q S n t u v z j)) : derives G (result B Q S n t u v z j).
Proof. eapply enlarge_seed;[apply ArithmeticPullbackBounds.source_seed|exact HP]. Defined.
Definition equal_n G B Q S n t u v z j w (HE:derives G (Eq n w)) (HR:derives G (result B Q S n t u v z j)) : derives G (result B Q S w t u v z j).
Proof. pose proof (eq_subst G n w (result (shift_term B) (shift_term Q) (shift_term S) (Var 0) (shift_term t) (shift_term u) (shift_term v) (shift_term z) (shift_term j))) as H.
 unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.
Definition equal_t G B Q S n t u v z j w (HE:derives G (Eq t w)) (HR:derives G (result B Q S n t u v z j)) : derives G (result B Q S n w u v z j).
Proof. pose proof (eq_subst G t w (result (shift_term B) (shift_term Q) (shift_term S) (shift_term n) (Var 0) (shift_term u) (shift_term v) (shift_term z) (shift_term j))) as H.
 unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.
Definition equal_u G B Q S n t u v z j w (HE:derives G (Eq u w)) (HR:derives G (result B Q S n t u v z j)) : derives G (result B Q S n t w v z j).
Proof. pose proof (eq_subst G u w (result (shift_term B) (shift_term Q) (shift_term S) (shift_term n) (shift_term t) (Var 0) (shift_term v) (shift_term z) (shift_term j))) as H.
 unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.
Definition equal_v G B Q S n t u v z j w (HE:derives G (Eq v w)) (HR:derives G (result B Q S n t u v z j)) : derives G (result B Q S n t u w z j).
Proof. pose proof (eq_subst G v w (result (shift_term B) (shift_term Q) (shift_term S) (shift_term n) (shift_term t) (shift_term u) (Var 0) (shift_term z) (shift_term j))) as H.
 unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.
Definition equal_z G B Q S n t u v z j w (HE:derives G (Eq z w)) (HR:derives G (result B Q S n t u v z j)) : derives G (result B Q S n t u v w j).
Proof. pose proof (eq_subst G z w (result (shift_term B) (shift_term Q) (shift_term S) (shift_term n) (shift_term t) (shift_term u) (shift_term v) (Var 0) (shift_term j))) as H.
 unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.
Definition equal_j G B Q S n t u v z j w (HE:derives G (Eq j w)) (HR:derives G (result B Q S n t u v z j)) : derives G (result B Q S n t u v z w).
Proof. pose proof (eq_subst G j w (result (shift_term B) (shift_term Q) (shift_term S) (shift_term n) (shift_term t) (shift_term u) (shift_term v) (shift_term z) (Var 0))) as H.
 unfold inst in H;rewrite !result_subst,!instantiate_shift_term in H;cbn [subst_term replace_zero] in H;exact (H HE HR). Defined.

End ArithmeticPullbackSyntax.
