(** Bounded equality of accepted normal-step outputs across two independently chosen finite carriers. The shared normalized and original source certificates remain outside the motive; all varying scope/output bounds are extracted from the actual step facts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases ArithmeticAtomicNormalPromotion.
Module ArithmeticNormalUniqueSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition point V P W Q n t u v:=Imp (ArithmeticNormalStepProgram.fact V P ArithmeticNormalStepProgram.Step [n;t;u])
 (Imp (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.Step [n;t;v]) (Eq u v)).
Definition at_code V P W Q t:=alls 3 (Add V W) (point (up 3 V) (up 3 P) (up 3 W) (up 3 Q) (Var 2) (up 3 t) (Var 1) (Var 0)).
Definition property V P W Q:=at_code (shift_term V) (shift_term P) (shift_term W) (shift_term Q) (Var 0).
Lemma point_bounded V P W Q n t u v : bounded (point V P W Q n t u v).
Proof. apply bounded_imp;[apply ArithmeticNormalStepProgram.fact_bounded|apply bounded_imp;[apply ArithmeticNormalStepProgram.fact_bounded|constructor]]. Qed.
Lemma at_bounded V P W Q t : bounded (at_code V P W Q t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename V P W Q n t u v f : rename_formula f (point V P W Q n t u v)=point (rename_term f V) (rename_term f P) (rename_term f W) (rename_term f Q) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite !ArithmeticNormalStepProgram.fact_rename;reflexivity. Qed.
Lemma at_rename V P W Q t f : rename_formula f (at_code V P W Q t)=at_code (rename_term f V) (rename_term f P) (rename_term f W) (rename_term f Q) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst V P W Q n t u v f : subst_formula f (point V P W Q n t u v)=point (subst_term f V) (subst_term f P) (subst_term f W) (subst_term f Q) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite !ArithmeticNormalStepProgram.fact_subst;reflexivity. Qed.
Lemma at_subst V P W Q t f : subst_formula f (at_code V P W Q t)=at_code (subst_term f V) (subst_term f P) (subst_term f W) (subst_term f Q) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V P W Q t : inst t (property V P W Q)=at_code V P W Q t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V P W Q f : rename_formula (lift_rename f) (property V P W Q)=property (rename_term f V) (rename_term f P) (rename_term f W) (rename_term f Q).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V P W Q : past (property V P W Q)=before (property (shift_term V) (shift_term P) (shift_term W) (shift_term Q)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V P W Q n t u v (HA:derives G (at_code V P W Q t))
 (HF:derives G (ArithmeticNormalStepProgram.fact V P ArithmeticNormalStepProgram.Step [n;t;u]))
 (HS:derives G (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.Step [n;t;v])) : derives G (Eq u v).
Proof.
 pose (values:=fun i=>match i with 0=>v|1=>u|_=>n end).
 assert (HB:forall i,i<3->derives G (Le (values i) (Add V W))).
 { intros [|[|[|i]]] HI;try lia;unfold values.
   - eapply transitive;[apply reflects;exact (field_bound G Q (Succ W) Context [n;t;v] 2 HS)|apply extend_left].
   - eapply transitive;[apply reflects;exact (field_bound G P (Succ V) Context [n;t;u] 2 HF)|apply extend_right].
   - eapply transitive;[apply reflects;exact (field_bound G P (Succ V) Context [n;t;u] 0 HF)|apply extend_right]. }
 pose proof (assigned 3 G (Add V W) _ values HB HA) as H;rewrite point_subst,!assign_up in H;exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HS).
Defined.
Definition prior_value G V P W Q t s (HP:derives G (before (property V P W Q) t)) (HE:derives G (Le (Succ s) t)) : derives G (at_code V P W Q s).
Proof. pose proof (use_row G _ t s HP HE) as H;rewrite property_inst in H;exact H. Defined.
Definition guard q (side:bool) B N n a:=if side then Eq Zero Zero else
 ArithmeticNormalizedFacts.fact N (Succ B) (ArithmeticReadbackImageSyntax.normal_op (ArithmeticReadbackNodeCases.first_normal q)) [n;a].
Lemma guard_rename q side B N n a f : rename_formula f (guard q side B N n a)=guard q side (rename_term f B) (rename_term f N) (rename_term f n) (rename_term f a).
Proof. destruct side;[reflexivity|unfold guard;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity]. Qed.
Definition normal_guard G q B R m N n a
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (HG:derives G (guard q false B N n a)) : derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;a]).
Proof. destruct q;[exact HG|exact HG|eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact MN|exact HG]]. Defined.

End ArithmeticNormalUniqueSyntax.
