(** A bounded stopping-or-transition package. The positive branch retains one common chain, both actual normal steps, both Standard continuations, target scope and an exact one-unit decrease. No node-count uniqueness premise is needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticForwardTransitionBounds ArithmeticForwardState ArithmeticNormalStepProgram ArithmeticWitnessAssignments ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticForwardTransitionSyntax ArithmeticStandardExtensionBudget.
Module ArithmeticCountedForwardTransitionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticForwardTransitionBounds.ArithmeticForwardTransitionBounds.
Definition point B n t i c j u R N H S Q s v a b:=And
 (ArithmeticForwardTransitionSyntax.point B n t i c u R N H S Q s v a b)
 (Le b (ArithmeticStandardExtensionBudget.one_step u j)).
Lemma point_rename B n t i c j u R N H S Q s v a b rho : rename_formula rho (point B n t i c j u R N H S Q s v a b)=point (rename_term rho B) (rename_term rho n) (rename_term rho t) (rename_term rho i) (rename_term rho c) (rename_term rho j) (rename_term rho u) (rename_term rho R) (rename_term rho N) (rename_term rho H) (rename_term rho S) (rename_term rho Q) (rename_term rho s) (rename_term rho v) (rename_term rho a) (rename_term rho b).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticForwardTransitionSyntax.point_rename;reflexivity. Qed.
Lemma point_subst B n t i c j u R N H S Q s v a b sigma : subst_formula sigma (point B n t i c j u R N H S Q s v a b)=point (subst_term sigma B) (subst_term sigma n) (subst_term sigma t) (subst_term sigma i) (subst_term sigma c) (subst_term sigma j) (subst_term sigma u) (subst_term sigma R) (subst_term sigma N) (subst_term sigma H) (subst_term sigma S) (subst_term sigma Q) (subst_term sigma s) (subst_term sigma v) (subst_term sigma a) (subst_term sigma b).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticForwardTransitionSyntax.point_subst;reflexivity. Qed.
Lemma point_bounded B n t i c j u R N H S Q s v a b : bounded (point B n t i c j u R N H S Q s v a b).
Proof. apply bounded_and;[apply ArithmeticForwardTransitionSyntax.point_bounded|constructor]. Qed.
Definition package B n t i c j u:=exists_block 9 (storage B)
 (point (up 9 B) (up 9 n) (up 9 t) (up 9 i) (up 9 c) (up 9 j) (up 9 u) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition result B n t i c j u:=Or (Eq u c) (package B n t i c j u).
Lemma package_rename B n t i c j u rho : rename_formula rho (package B n t i c j u)=package (rename_term rho B) (rename_term rho n) (rename_term rho t) (rename_term rho i) (rename_term rho c) (rename_term rho j) (rename_term rho u).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,!up_rename;reflexivity. Qed.
Lemma result_rename B n t i c j u rho : rename_formula rho (result B n t i c j u)=result (rename_term rho B) (rename_term rho n) (rename_term rho t) (rename_term rho i) (rename_term rho c) (rename_term rho j) (rename_term rho u).
Proof. unfold result;cbn [rename_formula];rewrite package_rename;reflexivity. Qed.
Lemma package_subst B n t i c j u sigma : subst_formula sigma (package B n t i c j u)=package (subst_term sigma B) (subst_term sigma n) (subst_term sigma t) (subst_term sigma i) (subst_term sigma c) (subst_term sigma j) (subst_term sigma u).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;reflexivity. Qed.
Lemma result_subst B n t i c j u sigma : subst_formula sigma (result B n t i c j u)=result (subst_term sigma B) (subst_term sigma n) (subst_term sigma t) (subst_term sigma i) (subst_term sigma c) (subst_term sigma j) (subst_term sigma u).
Proof. unfold result;cbn [subst_formula];rewrite package_subst;reflexivity. Qed.
Lemma package_bounded B n t i c j u : bounded (package B n t i c j u).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma result_bounded B n t i c j u : bounded (result B n t i c j u).
Proof. apply bounded_or;[constructor|apply package_bounded]. Qed.
Definition introduce G B n t i c j u R N H S Q s v a b (BR:derives G (Le R (storage B))) (BN:derives G (Le N (storage B))) (BH:derives G (Le H (storage B))) (BS:derives G (Le S (storage B))) (BQ:derives G (Le Q (storage B))) (HP:derives G (point B n t i c j u R N H S Q s v a b)) : derives G (package B n t i c j u).
Proof.
 pose proof (ArithmeticForwardTransitionSyntax.state G B n t i c u R N H S Q s v a b (and_left _ _ _ HP)) as HS.
 pose proof (ArithmeticForwardState.normal_path G (target B) R N H S n s a c b v HS) as HC.
 pose proof (ArithmeticForwardState.other_path G (target B) R N H S n s a c b v HS) as HU.
 assert (Bs:derives G (Le s (storage B))) by (eapply transitive;[apply reflects;exact (field_bound G S (Succ (target B)) Context [n;s;a;c] 1 HC)|apply extend_right]).
 assert (Bv:derives G (Le v (storage B))) by (eapply transitive;[apply reflects;exact (field_bound G S (Succ (target B)) Context [n;s;b;v] 3 HU)|apply extend_right]).
 assert (Ba:derives G (Le a (storage B))) by (eapply transitive;[apply reflects;exact (field_bound G S (Succ (target B)) Context [n;s;a;c] 2 HC)|apply extend_right]).
 assert (Bb:derives G (Le b (storage B))) by (eapply transitive;[apply reflects;exact (field_bound G S (Succ (target B)) Context [n;s;b;v] 2 HU)|apply extend_right]).
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 9 _ _ (fun k=>match k with 0=>b|1=>a|2=>v|3=>s|4=>Q|5=>S|6=>H|7=>N|_=>R end)).
 - intros [|[|[|[|[|[|[|[|[|k]]]]]]]]] HK;try lia;assumption.
 - rewrite point_subst,!assign_up;exact HP.
Defined.

End ArithmeticCountedForwardTransitionSyntax.
Print Assumptions ArithmeticCountedForwardTransitionSyntax.introduce.
