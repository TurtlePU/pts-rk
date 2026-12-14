(** Bounded witnesses in the existing exact structural-count graph. *)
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
Module ArithmeticBoundedTermNodes.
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

Definition entry C H B t:=BEx B (ArithmeticTermNodesProgram.fact (shift_term C) (shift_term H) (shift_term t) (Var 0)).
Lemma entry_bounded C H B t : bounded (entry C H B t).
Proof. apply bounded_ex,ArithmeticTermNodesProgram.fact_bounded. Qed.
Lemma entry_rename C H B t f : rename_formula f (entry C H B t)=
 entry (rename_term f C) (rename_term f H) (rename_term f B) (rename_term f t).
Proof. unfold entry,BEx;cbn [rename_formula rename_term];rewrite ArithmeticTermNodesProgram.fact_rename,!rename_shift;reflexivity. Qed.
Lemma entry_subst C H B t f : subst_formula f (entry C H B t)=
 entry (subst_term f C) (subst_term f H) (subst_term f B) (subst_term f t).
Proof. unfold entry,BEx;cbn [subst_formula subst_term];rewrite ArithmeticTermNodesProgram.fact_subst,!lift_shift;reflexivity. Qed.
Definition introduce G C H B t s (HS:derives G (Le s B))
 (HC:derives G (ArithmeticTermNodesProgram.fact C H t s)) : derives G (entry C H B t).
Proof.
 apply (ex_intro _ _ s);cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticTermNodesProgram.fact_subst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption.
Defined.
Definition transport G C H B t u (HE:derives G (Eq t u)) (HF:derives G (entry C H B t)) : derives G (entry C H B u).
Proof.
 pose proof (eq_subst G t u (entry (shift_term C) (shift_term H) (shift_term B) (Var 0))) as D.
 unfold inst in D;rewrite !entry_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HF).
Defined.
Definition enlarge G C H B D t (HB:derives G (Le B D)) (HF:derives G (entry C H B t)) : derives G (entry C H D t).
Proof.
 pose proof (renaming _ _ Datatypes.S HB) as PB;cbn [rename_formula] in PB.
 eapply ex_elim;[exact HF|];unfold shift_formula;rewrite entry_rename.
 eapply introduce;[eapply transitive;[eapply and_left;apply here|relax PB]|eapply and_right;apply here].
Defined.
Definition shift G W T C H B k t u
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (Le (query W B) C))
 (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HE:derives G (entry C H B t)) : derives G (entry C H B u).
Proof.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT;cbn [rename_term] in PT.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticTermNodesProgram.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S HQ) as PQ;unfold query,ArithmeticTermNodesProgram.query in PQ;cbn [rename_formula] in PQ;rewrite invoke_rename in PQ;cbn [map] in PQ.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 eapply ex_elim;[exact HE|];unfold shift_formula;rewrite entry_rename.
 eapply introduce;[eapply and_left;apply here|].
 eapply ArithmeticShiftNodes.bounded_preserve;[relax PT|relax PN|eapply and_right;apply here|relax PF|eapply and_left;apply here|relax PQ].
Defined.
Definition leaf G C H B variable a
 (MN:derives G (ArithmeticTermNodesProgram.model C H))
 (HB:derives G (Le (Succ Zero) B))
 (HQ:derives G (Le (query (unary (leaf_tag variable) a) (Succ Zero)) C)) :
 derives G (entry C H B (unary (leaf_tag variable) a)).
Proof. eapply introduce;[exact HB|eapply ArithmeticTermNodesProgram.leaf;[exact MN|exact HQ]]. Defined.
End ArithmeticBoundedTermNodes.
