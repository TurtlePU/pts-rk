(** A bounded course-of-values statement for standardizing an arbitrary accepted original annotated step. The induction variable is the source term code; the quantitative result uses the separately certified structural node count. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOriginalStepProgram ArithmeticCountedModelBounds ArithmeticStandardExtensionBounds ArithmeticStandardExtensionBudget ArithmeticStandardBoundedPrefix ArithmeticStandardProgram ArithmeticTermNodesProgram ArithmeticStandardBounds.
Module ArithmeticAfterStepSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition base B:=Add B (ArithmeticCountedModelBounds.nodes B).
Definition result B U n start u z j:=ArithmeticStandardBoundedPrefix.result (ArithmeticStandardExtensionBounds.final_standard B) U n start u (ArithmeticStandardExtensionBudget.one_step z j).
Lemma base_rename B f : rename_term f (base B)=base (rename_term f B).
Proof. unfold base;cbn [rename_term];rewrite ArithmeticCountedModelBounds.nodes_rename;reflexivity. Qed.
Lemma result_rename B U n start u z j f : rename_formula f (result B U n start u z j)=result (rename_term f B) (rename_term f U) (rename_term f n) (rename_term f start) (rename_term f u) (rename_term f z) (rename_term f j).
Proof. unfold result;rewrite ArithmeticStandardBoundedPrefix.result_rename,ArithmeticStandardExtensionBounds.final_standard_rename,ArithmeticStandardExtensionBudget.one_step_rename;reflexivity. Qed.
Lemma base_subst B f : subst_term f (base B)=base (subst_term f B).
Proof. unfold base;cbn [subst_term];rewrite ArithmeticCountedModelBounds.nodes_subst;reflexivity. Qed.
Lemma result_subst B U n start u z j f : subst_formula f (result B U n start u z j)=result (subst_term f B) (subst_term f U) (subst_term f n) (subst_term f start) (subst_term f u) (subst_term f z) (subst_term f j).
Proof. unfold result;rewrite ArithmeticStandardBoundedPrefix.result_subst,ArithmeticStandardExtensionBounds.final_standard_subst,ArithmeticStandardExtensionBudget.one_step_subst;reflexivity. Qed.
Lemma result_bounded B U n start u z j : bounded (result B U n start u z j).
Proof. apply ArithmeticStandardBoundedPrefix.result_bounded. Qed.
Definition point B R S Q T U s n start j u z:=Imp (fact R (Succ B) Scope [n;s])
 (Imp (ArithmeticOriginalStepProgram.fact B Q n s u) (Imp (ArithmeticStandardProgram.fact B S n start j s)
 (Imp (ArithmeticTermNodesProgram.fact (ArithmeticCountedModelBounds.nodes B) T s z) (result B U n start u z j)))).
Lemma point_bounded B R S Q T U s n start j u z : bounded (point B R S Q T U s n start j u z).
Proof. unfold point;apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply ArithmeticOriginalStepProgram.fact_bounded|apply bounded_imp;[apply ArithmeticStandardProgram.fact_bounded|apply bounded_imp;[apply ArithmeticTermNodesProgram.fact_bounded|apply result_bounded]]]]. Qed.
Lemma point_rename B R S Q T U s n start j u z f : rename_formula f (point B R S Q T U s n start j u z)=point (rename_term f B) (rename_term f R) (rename_term f S) (rename_term f Q) (rename_term f T) (rename_term f U) (rename_term f s) (rename_term f n) (rename_term f start) (rename_term f j) (rename_term f u) (rename_term f z).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,ArithmeticOriginalStepProgram.fact_rename,ArithmeticStandardProgram.fact_rename,ArithmeticTermNodesProgram.fact_rename,result_rename;cbn [map rename_term];rewrite ArithmeticCountedModelBounds.nodes_rename;reflexivity. Qed.
Lemma point_subst B R S Q T U s n start j u z f : subst_formula f (point B R S Q T U s n start j u z)=point (subst_term f B) (subst_term f R) (subst_term f S) (subst_term f Q) (subst_term f T) (subst_term f U) (subst_term f s) (subst_term f n) (subst_term f start) (subst_term f j) (subst_term f u) (subst_term f z).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,ArithmeticOriginalStepProgram.fact_subst,ArithmeticStandardProgram.fact_subst,ArithmeticTermNodesProgram.fact_subst,result_subst;cbn [map subst_term];rewrite ArithmeticCountedModelBounds.nodes_subst;reflexivity. Qed.
Definition at_code B R S Q T U s:=alls 5 (base B) (point (up 5 B) (up 5 R) (up 5 S) (up 5 Q) (up 5 T) (up 5 U) (up 5 s) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property B R S Q T U:=at_code (shift_term B) (shift_term R) (shift_term S) (shift_term Q) (shift_term T) (shift_term U) (Var 0).
Lemma at_bounded B R S Q T U s : bounded (at_code B R S Q T U s).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename B R S Q T U s f : rename_formula f (at_code B R S Q T U s)=at_code (rename_term f B) (rename_term f R) (rename_term f S) (rename_term f Q) (rename_term f T) (rename_term f U) (rename_term f s).
Proof. unfold at_code;rewrite all_block_rename,point_rename,base_rename,!up_rename;cbn [rename_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma at_subst B R S Q T U s f : subst_formula f (at_code B R S Q T U s)=at_code (subst_term f B) (subst_term f R) (subst_term f S) (subst_term f Q) (subst_term f T) (subst_term f U) (subst_term f s).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,base_subst,!lifted_up;cbn [subst_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma property_inst B R S Q T U s : inst s (property B R S Q T U)=at_code B R S Q T U s.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename B R S Q T U f : rename_formula (lift_rename f) (property B R S Q T U)=property (rename_term f B) (rename_term f R) (rename_term f S) (rename_term f Q) (rename_term f T) (rename_term f U).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property B R S Q T U : past (property B R S Q T U)=before (property (shift_term B) (shift_term R) (shift_term S) (shift_term Q) (shift_term T) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition source_field G B S n start j s i (HF:derives G (ArithmeticStandardProgram.fact B S n start j s)) : derives G (Le (nth i [n;start;j;s] Zero) (base B)).
Proof. eapply transitive;[apply reflects;exact (field_bound G S (Succ B) Context [n;start;j;s] i HF)|apply extend_right]. Defined.
Definition use_at G B R S Q T U s n start j u z (HA:derives G (at_code B R S Q T U s))
 (HS:derives G (fact R (Succ B) Scope [n;s])) (HQ:derives G (ArithmeticOriginalStepProgram.fact B Q n s u))
 (HF:derives G (ArithmeticStandardProgram.fact B S n start j s)) (HZ:derives G (ArithmeticTermNodesProgram.fact (ArithmeticCountedModelBounds.nodes B) T s z)) : derives G (result B U n start u z j).
Proof.
 pose (a:=fun k=>match k with 4=>n|3=>start|2=>j|1=>u|_=>z end).
 assert (HB:forall k,k<5->derives G (Le (a k) (base B))).
 { intros [|[|[|[|[|k]]]]] HK;try lia;unfold a.
   - eapply transitive;[apply reflects;exact (field_bound G T (Succ (ArithmeticCountedModelBounds.nodes B)) Context [s;z] 1 HZ)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply reflects;exact (field_bound G Q (Succ B) Context [n;s;u] 2 HQ)|apply extend_right].
   - exact (source_field G B S n start j s 2 HF).
   - exact (source_field G B S n start j s 1 HF).
   - exact (source_field G B S n start j s 0 HF). }
 pose proof (assigned 5 G (base B) _ a HB HA) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HS) HQ) HF) HZ).
Defined.
Definition prior_value G B R S Q T U s a (HP:derives G (before (property B R S Q T U) s))
 (HA:derives G (Le (Succ a) s)) : derives G (at_code B R S Q T U a).
Proof. pose proof (use_row G _ s a HP HA) as D;rewrite property_inst in D;exact D. Defined.
Definition enlarge G B U n start u z j p e (HZ:derives G (Le z p)) (HJ:derives G (Le j e))
 (HR:derives G (result B U n start u z j)) : derives G (result B U n start u p e).
Proof. exact (ArithmeticStandardBoundedPrefix.enlarge G (ArithmeticStandardExtensionBounds.final_standard B) U n start u _ _ (ArithmeticStandardExtensionBudget.one_step_monotone G z j p e HZ HJ) HR). Defined.
Definition transport G B U n start u z j m root v
 (HN:derives G (Eq n m)) (HT:derives G (Eq start root)) (HU:derives G (Eq u v))
 (HR:derives G (result B U n start u z j)) : derives G (result B U m root v z j).
Proof.
 pose proof (renaming _ _ Datatypes.S HN) as PN;pose proof (renaming _ _ Datatypes.S HT) as PT;pose proof (renaming _ _ Datatypes.S HU) as PU.
 unfold result,ArithmeticStandardBoundedPrefix.result in HR;eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite result_rename.
 unfold result;eapply (ArithmeticStandardBoundedPrefix.introduce _ _ _ _ _ _ _ (Var 0));[eapply and_left;apply here|].
 rewrite <-ArithmeticStandardExtensionBounds.final_standard_rename.
 eapply ArithmeticStandardBounds.transport;[apply under;exact PN|apply under;exact PT|apply eq_reflexivity|apply under;exact PU|eapply and_right;apply here].
Defined.

End ArithmeticAfterStepSyntax.
