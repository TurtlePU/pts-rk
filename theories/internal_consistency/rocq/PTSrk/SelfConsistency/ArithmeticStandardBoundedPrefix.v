(** Compose counted head prefixes with bounded Standard witnesses in fixed models. The three-prefix specialization retains the exact beta substitution charge and derives all smaller intermediate count capacities. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStandardHeadPrepend ArithmeticStandardSubstitutionBudget ArithmeticStandardExtensionBudget.
Module ArithmeticStandardBoundedPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition result W S n t u b:=BEx b (ArithmeticStandardProgram.fact (shift_term W) (shift_term S) (shift_term n) (shift_term t) (Var 0) (shift_term u)).
Lemma result_bounded W S n t u b : bounded (result W S n t u b).
Proof. apply bounded_ex,ArithmeticStandardProgram.fact_bounded. Qed.
Lemma result_rename W S n t u b f : rename_formula f (result W S n t u b)=result (rename_term f W) (rename_term f S) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f b).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite ArithmeticStandardProgram.fact_rename;cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma result_subst W S n t u b f : subst_formula f (result W S n t u b)=result (subst_term f W) (subst_term f S) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f b).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite ArithmeticStandardProgram.fact_subst;cbn [subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G W S n t u b c (HC:derives G (Le c b)) (HF:derives G (ArithmeticStandardProgram.fact W S n t c u)) : derives G (result W S n t u b).
Proof. apply (ex_intro _ _ c);cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticStandardProgram.fact_subst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption. Defined.
Definition enlarge G W S n t u b d (HB:derives G (Le b d)) (HR:derives G (result W S n t u b)) : derives G (result W S n t u d).
Proof. pose proof (renaming _ _ Datatypes.S HB) as PB.
 unfold result in HR;eapply ex_elim;[exact HR|]. unfold shift_formula;rewrite result_rename.
 eapply (introduce _ _ _ _ _ _ _ (Var 0));[eapply transitive;[eapply and_left;apply here|apply under;exact PB]|eapply and_right;apply here]. Defined.
Definition prepend G N T V H W S n t a u h b
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (BC:derives G (Le (Add h b) N)) (BU:derives G (Le u N))
 (HH:derives G (ArithmeticHeadPathProgram.fact V H n t h a))
 (HR:derives G (result W S n a u b)) : derives G (result W S n t u (Add h b)).
Proof.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH;cbn [rename_term] in PMH.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticStandardProgram.model_rename in PMS;cbn [rename_term] in PMS.
 pose proof (renaming _ _ Datatypes.S CV) as PCV;cbn [rename_formula] in PCV;rewrite ArithmeticStandardBounds.limit_rename in PCV.
 pose proof (renaming _ _ Datatypes.S CW) as PCW;cbn [rename_formula] in PCW;rewrite ArithmeticStandardBounds.limit_rename in PCW.
 pose proof (renaming _ _ Datatypes.S BC) as PBC;cbn [rename_formula rename_term] in PBC.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU.
 pose proof (renaming _ _ Datatypes.S HH) as PHH;rewrite ArithmeticHeadPathProgram.fact_rename in PHH.
 unfold result in HR;eapply ex_elim;[exact HR|]. unfold shift_formula;rewrite result_rename;cbn [rename_term].
 eapply (introduce _ _ _ _ _ _ _ (Add (shift_term h) (Var 0))).
 - apply ArithmeticAdditionOrder.right_monotone;eapply and_left;apply here.
 - eapply (ArithmeticStandardHeadPrepend.prepend _ (shift_term N) (shift_term T) (shift_term V) (shift_term H) (shift_term W) (shift_term S) (shift_term h) (shift_term n) (shift_term t) (shift_term a) (Var 0) (shift_term u));
   [apply under;exact PMH|apply under;exact PMS|apply under;exact PCV|apply under;exact PCW| |apply under;exact PBU|apply under;exact PHH|eapply and_right;apply here].
   eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;eapply and_left;apply here|apply under;exact PBC].
Defined.
Definition one_plus G x : derives G (Eq (Add (Succ Zero) x) (Succ x)).
Proof. eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply successor,ArithmeticAdditionOrder.left_zero]. Defined.
Definition prepend_one G N T V H W S n t a u b
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (BC:derives G (Le (Succ b) N)) (BU:derives G (Le u N))
 (HH:derives G (ArithmeticHeadPathProgram.fact V H n t (Succ Zero) a))
 (HR:derives G (result W S n a u b)) : derives G (result W S n t u (Succ b)).
Proof. eapply enlarge;[eapply right_equality;[apply one_plus|apply reflexive]|].
 eapply prepend;[exact MH|exact MS|exact CV|exact CW| |exact BU|exact HH|exact HR].
 eapply left_equality;[apply symmetry,one_plus|exact BC]. Defined.
Definition beta_prefixes G N T V H W S n t f r a u h hf i l z
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (BC:derives G (Le (ArithmeticStandardExtensionBudget.beta_charge h hf i l z) N))
 (BU:derives G (Le u N))
 (H0:derives G (ArithmeticHeadPathProgram.fact V H n t h f))
 (H1:derives G (ArithmeticHeadPathProgram.fact V H n f hf r))
 (H2:derives G (ArithmeticHeadPathProgram.fact V H n r (Succ Zero) a))
 (HR:derives G (result W S n a u (ArithmeticStandardSubstitutionBudget.charge i z l))) :
 derives G (result W S n t u (ArithmeticStandardExtensionBudget.beta_charge h hf i l z)).
Proof.
 eapply (prepend G N T V H W S n t f u h (Add hf (Succ (ArithmeticStandardSubstitutionBudget.charge i z l))));
 [exact MH|exact MS|exact CV|exact CW|exact BC|exact BU|exact H0|].
 assert (BC1:derives G (Le (Add hf (Succ (ArithmeticStandardSubstitutionBudget.charge i z l))) N)) by
   (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact BC]).
 eapply (prepend G N T V H W S n f r u hf (Succ (ArithmeticStandardSubstitutionBudget.charge i z l)));
 [exact MH|exact MS|exact CV|exact CW|exact BC1|exact BU|exact H1|].
 eapply prepend_one;[exact MH|exact MS|exact CV|exact CW| |exact BU|exact H2|exact HR].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact BC1].
Defined.

End ArithmeticStandardBoundedPrefix.
