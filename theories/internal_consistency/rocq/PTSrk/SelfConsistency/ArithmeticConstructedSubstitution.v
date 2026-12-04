(** Fully constructed counted Standard substitution inside EA. Starting only from original source models, scopes and paths, construct and hide all forty auxiliaries, both actual substitution outputs and the exact target node count; retain six genuine output models and the structural charge. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedModelBounds ArithmeticCountedModelSyntax ArithmeticCountedModelBridge ArithmeticModelTelescope ArithmeticConstructedSubstitutionInput ArithmeticConstructedSubstitutionSyntax ArithmeticConstructedSubstitutionValues ArithmeticHeadSubstitutionOperations ArithmeticTermNodesSyntax.
Module ArithmeticConstructedSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticConstructedSubstitutionInput.ArithmeticConstructedSubstitutionInput ArithmeticConstructedSubstitutionSyntax.ArithmeticConstructedSubstitutionSyntax.
Definition after_substitutions G B R N H S n k u v l t j s f a b (HI:derives G (inputs B R N H S n k u v l t j s)) (HP:derives G (ArithmeticCountedModelSyntax.point B f)) (HA:derives G (fact (f 5) (Succ (sub B)) Substitute [k;u;t;a])) (HB:derives G (fact (f 5) (Succ (sub B)) Substitute [k;v;s;b])) : derives G (package B n k u v l t j s).
Proof.
 pose proof (ArithmeticConstructedSubstitutionValues.node_count G B R N H S n k u v l t j s f HI HP) as V.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite ArithmeticCountedModelSyntax.point_rename in PP.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;rewrite fact_rename in PHA;cbn [map rename_term] in PHA;rewrite sub_rename in PHA.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;rewrite fact_rename in PHB;cbn [map rename_term] in PHB;rewrite sub_rename in PHB.
 unfold ArithmeticTermNodesSyntax.result in V;eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply (ArithmeticConstructedSubstitutionValues.finish _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term n) (shift_term k) (shift_term u) (shift_term v) (shift_term l) (shift_term t) (shift_term j) (shift_term s) (fun i=>shift_term (f i)) (shift_term a) (shift_term b) (Var 0));[apply under;exact PI|apply under;exact PP|apply under;exact PHA|apply under;exact PHB|eapply and_right;eapply and_right;apply here].
Defined.
Definition after_source G B R N H S n k u v l t j s f a (HI:derives G (inputs B R N H S n k u v l t j s)) (HP:derives G (ArithmeticCountedModelSyntax.point B f)) (HA:derives G (fact (f 5) (Succ (sub B)) Substitute [k;u;t;a])) : derives G (package B n k u v l t j s).
Proof.
 pose proof (ArithmeticConstructedSubstitutionValues.right_substitution G B R N H S n k u v l t j s f HI HP) as V.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite ArithmeticCountedModelSyntax.point_rename in PP.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;rewrite fact_rename in PHA;cbn [map rename_term] in PHA;rewrite sub_rename in PHA.
 unfold ArithmeticHeadSubstitutionOperations.intermediate in V.
 change (derives G (BEx (sub B) (fact (shift_term (f 5)) (Succ (shift_term (sub B))) Substitute [shift_term k;shift_term v;shift_term s;Var 0]))) in V.
 unfold shift_term in V;rewrite sub_rename in V;eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_substitutions _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term n) (shift_term k) (shift_term u) (shift_term v) (shift_term l) (shift_term t) (shift_term j) (shift_term s) (fun i=>shift_term (f i)) (shift_term a) (Var 0));[apply under;exact PI|apply under;exact PP|apply under;exact PHA|eapply and_right;apply here].
Defined.
Definition with_models G B R N H S n k u v l t j s f (HI:derives G (inputs B R N H S n k u v l t j s)) (HP:derives G (ArithmeticCountedModelSyntax.point B f)) : derives G (package B n k u v l t j s).
Proof.
 pose proof (ArithmeticConstructedSubstitutionValues.left_substitution G B R N H S n k u v l t j s f HI HP) as V.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite ArithmeticCountedModelSyntax.point_rename in PP.
 unfold ArithmeticHeadSubstitutionOperations.intermediate in V.
 change (derives G (BEx (sub B) (fact (shift_term (f 5)) (Succ (shift_term (sub B))) Substitute [shift_term k;shift_term u;shift_term t;Var 0]))) in V.
 unfold shift_term in V;rewrite sub_rename in V;eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply (after_source _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term n) (shift_term k) (shift_term u) (shift_term v) (shift_term l) (shift_term t) (shift_term j) (shift_term s) (fun i=>shift_term (f i)) (Var 0));[apply under;exact PI|apply under;exact PP|eapply and_right;apply here].
Defined.
Definition transport G B R N H S n k u v l t j s (HI:derives G (inputs B R N H S n k u v l t j s)) : derives G (package B n k u v l t j s).
Proof.
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests B) G _ HI) as PI.
 rewrite ArithmeticCountedModelSyntax.requests_length in PI;unfold raise in PI;rewrite inputs_rename in PI.
 apply (ArithmeticCountedModelBridge.use_point G B (package B n k u v l t j s)).
 unfold raise;rewrite package_rename.
 eapply (with_models _ (up 40 B) (up 40 R) (up 40 N) (up 40 H) (up 40 S) (up 40 n) (up 40 k) (up 40 u) (up 40 v) (up 40 l) (up 40 t) (up 40 j) (up 40 s) (fun i=>Var (39-i)));[apply under;exact PI|apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 13 (Imp (inputs (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)) (package (Var 12) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 13 apply all_intro;apply imp_intro;eapply (transport _ (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));apply here. Defined.
(** The four source models can also be constructed independently by the
    existing least-model theorems. Keeping them supplied preserves arbitrary
    original source paths; every auxiliary/output model and witness above is
    constructed inside EA. *)

End ArithmeticConstructedSubstitution.
