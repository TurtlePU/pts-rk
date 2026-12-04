(** A bounded EA deduction of the multiplicative node bound for every actual structural replacement, including both annotated binder fields. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementProgram ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesPreservation ArithmeticProductComparison ArithmeticReadbackMassLinear ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementNodesCases.
Module ArithmeticReplacementNodes.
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

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Import ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.
Import ArithmeticReplacementNodesSyntax.ArithmeticReplacementNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticReplacementNodesCases.ArithmeticReplacementNodesCases.
Definition point_step G P K t n E u d
 (HM:derives G (conditions P)) (HC:derives G (capacity P K))
 (HP:derives G (before (property P K) t))
 (HL:derives G (listed P E)) (HN:derives G (count P t d))
 (HF:derives G (replacement P n E t u)) (HB:derives G (Le (Mul d (entry_bound P)) K)) : derives G (result P d u).
Proof.
 eapply ArithmeticRawReplacementProgram.cases;[|exact (raw_model G P HM)|exact HF].
 split;[eapply sort_branch;eassumption|].
 split;[eapply variable_branch;eassumption|].
 split;[eapply binder_branch;eassumption|].
 split;[eapply binder_branch;eassumption|].
 split;[eapply application_branch;eassumption|exact tt].
Defined.
Definition at_step G P K t (HM:derives G (conditions P)) (HC:derives G (capacity P K))
 (HP:derives G (before (property P K) t)) : derives G (at_code P K t).
Proof.
 pose proof (push 4 (range P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (range P) G _ HC) as PC;unfold raise in PC;rewrite capacity_rename in PC.
 pose proof (push 4 (range P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
 eapply point_step;[relax PM|relax PC|relax PP|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition all_bounded G P K (HM:derives G (conditions P)) (HC:derives G (capacity P K)) : derives G (All (property P K)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite capacity_rename in PC.
 apply all_intro,imp_intro;eapply at_step;[relax PM|relax PC|].
 match goal with |-derives ?G _=>refine (eq_rect _ (fun A=>derives G A) _ _ (past_property P K)) end;apply here.
Defined.
Definition preserve G P K t n E u d
 (HM:derives G (conditions P)) (HC:derives G (capacity P K))
 (HL:derives G (listed P E)) (HN:derives G (count P t d))
 (HF:derives G (replacement P n E t u)) (HB:derives G (Le (Mul d (entry_bound P)) K)) : derives G (result P d u).
Proof.
 pose proof (all_elim G _ t (all_bounded G P K HM HC)) as HP;rewrite property_inst in HP.
 exact (use_at G P K t n E u d HP HL HN HF HB).
Defined.
Definition bound G P t n E u d
 (HM:derives G (conditions P)) (HC:derives G (capacity P (Mul d (entry_bound P))))
 (HL:derives G (listed P E)) (HN:derives G (count P t d))
 (HF:derives G (replacement P n E t u)) : derives G (result P d u).
Proof. eapply preserve;[exact HM|exact HC|exact HL|exact HN|exact HF|apply reflexive]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 10
 (let P:=EnvironmentNodeParameters (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) in
 Imp (conditions P) (Imp (capacity P (Var 0)) (All (property P (Var 0))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 10 apply all_intro;do 2 apply imp_intro;apply all_bounded;[apply under,here|apply here]. Defined.
End ArithmeticReplacementNodes.
Print Assumptions ArithmeticReplacementNodes.bound.
Print Assumptions ArithmeticReplacementNodes.universal.
