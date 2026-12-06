(** Bounded source-code induction for translating an accepted weak target to the independent original-step graph. The exact output query capacity is explicit and descends under annotated constructors; all source fields are obtained from the actual accepted fact. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAFormulaTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOriginalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalStepProgram ArithmeticWitnessAssignments.
Module ArithmeticWeakOriginalSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition point V T W U n t d u:=Imp (ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])
 (Imp (Le (ArithmeticOriginalStepProgram.query n t u) W) (ArithmeticOriginalStepProgram.fact W U n t u)).
Definition at_code V T W U t:=alls 3 V (point (up 3 V) (up 3 T) (up 3 W) (up 3 U) (Var 2) (up 3 t) (Var 1) (Var 0)).
Definition property V T W U:=at_code (shift_term V) (shift_term T) (shift_term W) (shift_term U) (Var 0).
Lemma point_bounded V T W U n t d u : bounded (point V T W U n t d u).
Proof. apply bounded_imp;[apply ArithmeticNormalizedFacts.fact_bounded|apply bounded_imp;[constructor|apply ArithmeticOriginalStepProgram.fact_bounded]]. Qed.
Lemma at_bounded V T W U t : bounded (at_code V T W U t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename V T W U n t d u f : rename_formula f (point V T W U n t d u)=point (rename_term f V) (rename_term f T) (rename_term f W) (rename_term f U) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.fact_rename,ArithmeticOriginalStepProgram.query_rename,ArithmeticOriginalStepProgram.fact_rename;reflexivity. Qed.
Lemma at_rename V T W U t f : rename_formula f (at_code V T W U t)=at_code (rename_term f V) (rename_term f T) (rename_term f W) (rename_term f U) (rename_term f t).
Proof. unfold at_code; ea_block point_rename. Qed.
Lemma point_subst V T W U n t d u f : subst_formula f (point V T W U n t d u)=point (subst_term f V) (subst_term f T) (subst_term f W) (subst_term f U) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold point;cbn [subst_formula];unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticOriginalStepProgram.query_subst,ArithmeticOriginalStepProgram.fact_subst;reflexivity. Qed.
Lemma at_subst V T W U t f : subst_formula f (at_code V T W U t)=at_code (subst_term f V) (subst_term f T) (subst_term f W) (subst_term f U) (subst_term f t).
Proof. unfold at_code; ea_block point_subst. Qed.
Lemma property_inst V T W U t : inst t (property V T W U)=at_code V T W U t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V T W U f : rename_formula (lift_rename f) (property V T W U)=property (rename_term f V) (rename_term f T) (rename_term f W) (rename_term f U).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V T W U : past (property V T W U)=before (property (shift_term V) (shift_term T) (shift_term W) (shift_term U)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V T W U n t d u (HA:derives G (at_code V T W U t))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])) (HB:derives G (Le (ArithmeticOriginalStepProgram.query n t u) W)) : derives G (ArithmeticOriginalStepProgram.fact W U n t u).
Proof.
 pose (values:=fun i=>match i with 0=>u|1=>d|_=>n end).
 assert (BV:forall i,i<3->derives G (Le (values i) V)).
 { intros [|[|[|i]]] HI;try lia;unfold values;apply reflects;first [exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;u] 3 HF)|exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;u] 2 HF)|exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;u] 0 HF)]. }
 pose proof (assigned 3 G V _ values BV HA) as H;rewrite point_subst,!assign_up in H;exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HB).
Defined.
Definition prior_value G V T W U t s (HP:derives G (before (property V T W U) t)) (HS:derives G (Le (Succ s) t)) : derives G (at_code V T W U s).
Proof. pose proof (use_row G _ t s HP HS) as H;rewrite property_inst in H;exact H. Defined.

End ArithmeticWeakOriginalSyntax.
