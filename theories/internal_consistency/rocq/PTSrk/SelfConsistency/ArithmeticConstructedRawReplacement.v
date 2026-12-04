(** Construct raw replacement and original output Scope while retaining only the two models needed by consumers. The auxiliary lookup model is constructed and hidden internally. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotality ArithmeticRawReplacementTotalModelSyntax ArithmeticRawReplacementTotalModels ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticRawReplacementProgram ArithmeticHornModelSubstitution ArithmeticWitnessAssignments.
Module ArithmeticConstructedRawReplacement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalModelSyntax.ArithmeticRawReplacementTotalModelSyntax.
Definition point Q n k E t S T:=And (ArithmeticCheckerFacts.model (size Q) S (Succ (size Q)))
 (And (ArithmeticRawReplacementProgram.model (size Q) S (Succ (size Q)) T (Succ (size Q)))
 (certificate (instance Q Zero S T) k n E t)).
Definition package Q n k E t:=exists_block 2 (cap Q)
 (point (ArithmeticIteratedEnvironmentSetup.up_parameters 2 Q) (up 2 n) (up 2 k) (up 2 E) (up 2 t) (Var 1) (Var 0)).
Lemma point_rename Q n k E t S T f : rename_formula f (point Q n k E t S T)=
 point (ArithmeticIteratedEnvironmentSetup.rename_parameters f Q) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f t) (rename_term f S) (rename_term f T).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticRawReplacementProgram.model_rename,certificate_rename,instance_rename,!size_rename;reflexivity. Qed.
Lemma point_subst Q n k E t S T f : subst_formula f (point Q n k E t S T)=
 point (ArithmeticIteratedEnvironmentSetup.subst_parameters f Q) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f t) (subst_term f S) (subst_term f T).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticRawReplacementProgram.model_subst,certificate_subst,instance_subst,!size_subst;reflexivity. Qed.
Lemma package_rename Q n k E t f : rename_formula f (package Q n k E t)=package (ArithmeticIteratedEnvironmentSetup.rename_parameters f Q) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f t).
Proof. unfold package;rewrite block_rename,point_rename,ArithmeticIteratedEnvironmentSetup.up_parameters_rename,!up_rename,cap_rename;reflexivity. Qed.
Definition introduce G Q n k E t S T (BS:derives G (Le S (cap Q))) (BT:derives G (Le T (cap Q)))
 (HP:derives G (point Q n k E t S T)) : derives G (package Q n k E t).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>T|_=>S end)).
 - intros [|[|z]] Hz;try lia;assumption.
 - rewrite point_subst,ArithmeticIteratedEnvironmentSetup.parameters_assign,!assign_up;exact HP.
Defined.
Definition from_models G Q H S T n k E t
 (HM:derives G (conditions (instance Q H S T))) (BS:derives G (Le S (cap Q))) (BT:derives G (Le T (cap Q)))
 (HE:derives G (ArithmeticIteratedEnvironmentSyntax.source_scoped Q n k E))
 (HT:derives G (ArithmeticCheckerFacts.fact (ArithmeticIteratedEnvironmentSetup.base_table Q) (Succ (ArithmeticIteratedEnvironmentSetup.base_bound Q)) Scope [k;t])) :
 derives G (package Q n k E t).
Proof.
 eapply introduce;[exact BS|exact BT|].
 apply and_intro;[exact (output_model G (instance Q H S T) HM)|].
 apply and_intro;[exact (raw_model G (instance Q H S T) HM)|].
 exact (ArithmeticRawReplacementTotality.replacement_total G (instance Q H S T) t n k E HM HE HT).
Defined.
Definition construct G Q n k E t (HM:derives G (ArithmeticIteratedEnvironmentSetup.conditions Q))
 (HE:derives G (ArithmeticIteratedEnvironmentSyntax.source_scoped Q n k E))
 (HT:derives G (ArithmeticCheckerFacts.fact (ArithmeticIteratedEnvironmentSetup.base_table Q) (Succ (ArithmeticIteratedEnvironmentSetup.base_bound Q)) Scope [k;t])) :
 derives G (package Q n k E t).
Proof.
 pose proof (push 3 (cap Q) G _ HE) as PE;unfold raise in PE;rewrite ArithmeticIteratedEnvironmentSyntax.source_scoped_rename in PE.
 pose proof (push 3 (cap Q) G _ HT) as PT;unfold raise in PT;rewrite ArithmeticCheckerFacts.fact_rename in PT;cbn [List.map rename_term] in PT.
 pose proof (ArithmeticRawReplacementTotalModels.construct G Q HM) as HX0.
 unfold ArithmeticRawReplacementTotalModelSyntax.package in HX0;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HX0].
 unfold raise;rewrite package_rename.
 eapply (from_models _ (ArithmeticIteratedEnvironmentSetup.up_parameters 3 Q) (Var 2) (Var 1) (Var 0));
 [apply here| | |relax PE|relax PT].
 - pose proof (variable_bound 3 (cap Q) G 1 ltac:(lia)) as BS.
   unfold up in BS;rewrite cap_rename in BS;apply under;exact BS.
 - pose proof (variable_bound 3 (cap Q) G 0 ltac:(lia)) as BT.
   unfold up in BT;rewrite cap_rename in BT;apply under;exact BT.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 21
 (let Q:=ArithmeticIteratedEnvironmentSetup.IteratedEnvironmentParameters (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) in
 Imp (ArithmeticIteratedEnvironmentSetup.conditions Q)
 (Imp (ArithmeticIteratedEnvironmentSyntax.source_scoped Q (Var 3) (Var 2) (Var 1))
 (Imp (ArithmeticCheckerFacts.fact (ArithmeticIteratedEnvironmentSetup.base_table Q) (Succ (ArithmeticIteratedEnvironmentSetup.base_bound Q)) Scope [Var 2;Var 0])
 (package Q (Var 3) (Var 2) (Var 1) (Var 0))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 21 apply all_intro;do 3 apply imp_intro;eapply construct;[apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticConstructedRawReplacement.
