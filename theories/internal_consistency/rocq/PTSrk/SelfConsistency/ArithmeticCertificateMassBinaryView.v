(** Internal pair decomposition of certificate mass, including opaque input
    codes. Every recovered child has an actual fact in the same least graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCertificateMassProgram ArithmeticTermNodesBounds ArithmeticScopeConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticSerializationBounds ArithmeticTreeCodes ArithmeticStructuralCallBounds ArithmeticPairDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticCertificateMassViews ArithmeticReadbackMassConstructors.
Module ArithmeticCertificateMassBinaryView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCertificateMassProgram.ArithmeticCertificateMassProgram ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning.

Import ArithmeticTreeCodes.ArithmeticTreeCodes.

Definition point V H tag a b s z i j:=And
 (Le (ArithmeticReadbackMassConstructors.binary_mass z i j) s)
 (And (fact V H (atom tag) z) (And (fact V H a i) (fact V H b j))).
Definition view V H tag a b s:=exists_block 3 V
 (point (up 3 V) (up 3 H) tag (up 3 a) (up 3 b) (up 3 s) (Var 2) (Var 1) (Var 0)).
Lemma point_rename V H tag a b s z i j rho : rename_formula rho (point V H tag a b s z i j)=
 point (rename_term rho V) (rename_term rho H) tag (rename_term rho a) (rename_term rho b) (rename_term rho s)
 (rename_term rho z) (rename_term rho i) (rename_term rho j).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;unfold atom;rewrite numeral_rename;reflexivity. Qed.
Lemma point_subst V H tag a b s z i j rho : subst_formula rho (point V H tag a b s z i j)=
 point (subst_term rho V) (subst_term rho H) tag (subst_term rho a) (subst_term rho b) (subst_term rho s)
 (subst_term rho z) (subst_term rho i) (subst_term rho j).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;unfold atom;rewrite numeral_subst;reflexivity. Qed.
Lemma view_rename V H tag a b s rho : rename_formula rho (view V H tag a b s)=
 view (rename_term rho V) (rename_term rho H) tag (rename_term rho a) (rename_term rho b) (rename_term rho s).
Proof. unfold view;rewrite block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition introduce G V H tag a b s z i j
 (HB:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z i j) s))
 (HZ:derives G (fact V H (atom tag) z))
 (HA:derives G (fact V H a i)) (HC:derives G (fact V H b j)) : derives G (view V H tag a b s).
Proof.
 unfold view;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun k=>match k with 0=>j|1=>i|_=>z end)).
 - intros [|[|[|k]]] HK;try lia;apply reflects;
   [exact (field_bound G H (Succ V) Context [b;j] 1 HC)|exact (field_bound G H (Succ V) Context [a;i] 1 HA)|
    exact (field_bound G H (Succ V) Context [atom tag;z] 1 HZ)].
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up;
   apply and_intro;[exact HB|apply and_intro;[exact HZ|apply and_intro;assumption]].
Defined.
Definition inner G V H tag a b s z m
 (HM:derives G (model V H)) (HS:derives G (Le (Succ (Add z m)) s))
 (HZ:derives G (fact V H (atom tag) z)) (HF:derives G (fact V H (pair_term a b) m)) :
 derives G (view V H tag a b s).
Proof.
 pose proof (push 2 V G _ HS) as PS;unfold raise in PS;cbn [rename_formula rename_term] in PS.
 pose proof (push 2 V G _ HZ) as PZ;unfold raise in PZ;rewrite fact_rename in PZ;unfold atom in PZ;rewrite numeral_rename in PZ.
 pose proof (ArithmeticCertificateMassViews.pair_view G V H a b m HM HF) as HV.
 unfold ArithmeticCertificateMassViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite view_rename.
 eapply introduce.
 - eapply transitive;[apply successor_monotone,ArithmeticAdditionOrder.right_monotone;eapply and_left;apply here|relax PS].
 - relax PZ.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition binary_view G V H tag a b s (HM:derives G (model V H))
 (HF:derives G (fact V H (binary tag a b) s)) : derives G (view V H tag a b s).
Proof.
 pose proof (push 2 V G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (ArithmeticCertificateMassViews.pair_view G V H (atom tag) (pair_term a b) s HM HF) as HV.
 unfold ArithmeticCertificateMassViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite view_rename.
 eapply inner;[relax PM|eapply and_left;apply here| |].
 - match goal with |-derives (?A::?G) _=>pose proof (and_left _ _ _ (and_right _ _ _ (here G A))) as HZ end.
   unfold up,atom in HZ;rewrite numeral_rename in HZ;unfold up,atom;rewrite numeral_rename;exact HZ.
 -
 eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticCertificateMassBinaryView.
Print Assumptions ArithmeticCertificateMassBinaryView.binary_view.
