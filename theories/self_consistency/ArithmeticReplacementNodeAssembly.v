(** The existing positive-scale pair estimate gives the exact multiplicative raw-node budget. Child witnesses are constructed counts, not numerical oracles. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticReadbackMassLinear.
Module ArithmeticReplacementNodeAssembly.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticBoundedTermNodes.ArithmeticBoundedTermNodes.
Definition value C H t B s:=And (Le s B) (ArithmeticTermNodesProgram.fact C H t s).
Lemma value_rename C H t B s f : rename_formula f (value C H t B s)=
 value (rename_term f C) (rename_term f H) (rename_term f t) (rename_term f B) (rename_term f s).
Proof. unfold value;cbn [rename_formula];rewrite ArithmeticTermNodesProgram.fact_rename;reflexivity. Qed.
Definition node_values G C H q a b i j B x y
 (MN:derives G (ArithmeticTermNodesProgram.model C H))
 (HP:derives G (Le (Succ Zero) B))
 (HQ:derives G (Le (query (binary (tag q) a b) (Mul (Succ (Add i j)) B)) C))
 (HA:derives G (value C H a (Mul i B) x)) (HY:derives G (value C H b (Mul j B) y)) :
 derives G (entry C H (Mul (Succ (Add i j)) B) (binary (tag q) a b)).
Proof.
 assert (HS:derives G (Le (Succ (Add x y)) (Mul (Succ (Add i j)) B))).
 { apply ArithmeticReadbackMassLinear.weighted_pair;[exact HP|eapply and_left;exact HA|eapply and_left;exact HY]. }
 eapply introduce;[exact HS|].
 eapply ArithmeticTermNodesProgram.node;[exact MN|eapply and_right;exact HA|eapply and_right;exact HY|].
 eapply transitive;[apply query_monotone;[apply reflexive|exact HS]|exact HQ].
Defined.
Definition node_left G C H q a b i j B x
 (MN:derives G (ArithmeticTermNodesProgram.model C H))
 (HP:derives G (Le (Succ Zero) B))
 (HQ:derives G (Le (query (binary (tag q) a b) (Mul (Succ (Add i j)) B)) C))
 (HA:derives G (value C H a (Mul i B) x)) (HY:derives G (entry C H (Mul j B) b)) :
 derives G (entry C H (Mul (Succ (Add i j)) B) (binary (tag q) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticTermNodesProgram.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S HP) as PP;cbn [rename_formula rename_term] in PP.
 pose proof (renaming _ _ Datatypes.S HQ) as PQ;unfold query,ArithmeticTermNodesProgram.query in PQ;cbn [rename_formula] in PQ;rewrite invoke_rename in PQ;cbn [map rename_term] in PQ;rewrite binary_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HA) as PX;rewrite value_rename in PX;cbn [rename_term] in PX.
 eapply ex_elim;[exact HY|];unfold shift_formula;rewrite entry_rename,binary_rename;cbn [rename_term].
 eapply node_values;[relax PN|relax PP|relax PQ|relax PX|apply here].
Defined.
Definition node G C H q a b i j B
 (MN:derives G (ArithmeticTermNodesProgram.model C H))
 (HP:derives G (Le (Succ Zero) B))
 (HQ:derives G (Le (query (binary (tag q) a b) (Mul (Succ (Add i j)) B)) C))
 (HA:derives G (entry C H (Mul i B) a)) (HY:derives G (entry C H (Mul j B) b)) :
 derives G (entry C H (Mul (Succ (Add i j)) B) (binary (tag q) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticTermNodesProgram.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S HP) as PP;cbn [rename_formula rename_term] in PP.
 pose proof (renaming _ _ Datatypes.S HQ) as PQ;unfold query,ArithmeticTermNodesProgram.query in PQ;cbn [rename_formula] in PQ;rewrite invoke_rename in PQ;cbn [map rename_term] in PQ;rewrite binary_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HY) as PY;rewrite entry_rename in PY;cbn [rename_term] in PY.
 eapply ex_elim;[exact HA|];unfold shift_formula;rewrite entry_rename,binary_rename;cbn [rename_term].
 eapply node_left;[relax PN|relax PP|relax PQ|apply here|relax PY].
Defined.
End ArithmeticReplacementNodeAssembly.
