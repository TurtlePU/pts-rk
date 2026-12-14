(** Bounded source-code induction for raw replacement functionality. All universally instantiated fields are bounded by the two actual accepted facts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementConstructors.
Module ArithmeticRawReplacementFunctionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram.
Definition point W T t n E u v:=Imp (fact T (Succ W) Replace [n;E;t;u])
 (Imp (fact T (Succ W) Replace [n;E;t;v]) (Eq u v)).
Definition at_code W T t:=alls 4 W (point (up 4 W) (up 4 T) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property W T:=at_code (shift_term W) (shift_term T) (Var 0).
Lemma point_bounded W T t n E u v : bounded (point W T t n E u v).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|constructor]]. Qed.
Lemma point_rename W T t n E u v f : rename_formula f (point W T t n E u v)=
 point (rename_term f W) (rename_term f T) (rename_term f t) (rename_term f n) (rename_term f E) (rename_term f u) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst W T t n E u v s : subst_formula s (point W T t n E u v)=
 point (subst_term s W) (subst_term s T) (subst_term s t) (subst_term s n) (subst_term s E) (subst_term s u) (subst_term s v).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_bounded W T t : bounded (at_code W T t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename W T t f : rename_formula f (at_code W T t)=at_code (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst W T t s : subst_formula s (at_code W T t)=at_code (subst_term s W) (subst_term s T) (subst_term s t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst W T t : inst t (property W T)=at_code W T t.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T f : rename_formula (lift_rename f) (property W T)=property (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T : past (property W T)=before (property (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition at_unique G W T t n E u v (HP:derives G (at_code W T t))
 (HF:derives G (fact T (Succ W) Replace [n;E;t;u]))
 (HK:derives G (fact T (Succ W) Replace [n;E;t;v])) : derives G (Eq u v).
Proof.
 pose (s:=fun z=>match z with 0=>v|1=>u|2=>E|_=>n end).
 assert (HB:forall z,z<4->derives G (Le (s z) W)).
 { intros [|[|[|[|z]]]] Hz;try lia;unfold s.
 - exact (ArithmeticRawReplacementConstructors.recursive_field G W T Replace [n;E;t;v] 3 HK).
 - exact (ArithmeticRawReplacementConstructors.recursive_field G W T Replace [n;E;t;u] 3 HF).
 - exact (ArithmeticRawReplacementConstructors.recursive_field G W T Replace [n;E;t;u] 1 HF).
 - exact (ArithmeticRawReplacementConstructors.recursive_field G W T Replace [n;E;t;u] 0 HF). }
 pose proof (assigned 4 G W _ s HB HP) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ D HF) HK).
Defined.
Definition prior_value G W T t a (HP:derives G (before (property W T) t))
 (HA:derives G (Le (Succ a) t)) : derives G (at_code W T a).
Proof. pose proof (use_row G _ t a HP HA) as D;rewrite property_inst in D;exact D. Defined.

End ArithmeticRawReplacementFunctionSyntax.
