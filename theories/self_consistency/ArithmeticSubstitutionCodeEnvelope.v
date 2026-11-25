(** Uniform affine code bounds for the ORIGINAL substitution graph.
    This is an EA deduction by bounded input-code induction; the original
    annotation-preserving relation and both count certificates are retained. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSyntax ArithmeticScopeViews ArithmeticRawExponentBudget.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeNodes ArithmeticSubstitutionBinaryConstructors ArithmeticTermNodesPositive.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeLeaves ArithmeticSubstitutionCodeSteps.
Module ArithmeticSubstitutionCodeEnvelope.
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

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticSubstitutionCodeSetup.ArithmeticSubstitutionCodeSetup.
Import ArithmeticSubstitutionCodeSyntax.ArithmeticSubstitutionCodeSyntax.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors.
Import ArithmeticSubstitutionCodeLeaves.ArithmeticSubstitutionCodeLeaves ArithmeticSubstitutionCodeSteps.ArithmeticSubstitutionCodeSteps.
Definition point_step G W R N H K b C t n k a u s e
 (HM:derives G (models W R N H K b C))
 (HP:derives G (before (property W R N H K b C) t))
 (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (result K b e s u).
Proof.
 pose proof (data_substitution G W R N H K b C t n k a u s e HI) as HF.
 eapply checker;[|exact (syntax_model G W R N H K b C HM)|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [subst_sort;subst_below;subst_selected;subst_above;clause PiNode;clause LamNode;clause AppNode]
 G W R (Succ W) (invoke Substitute [k;a;t;u]) (result K b e s u)).
 split;[exact (copied_branch G subst_sort W R K b t k a u s e [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] eq_refl eq_refl (data_source G W R N H K b C t n k a u s e HI))|].
 split;[exact (copied_branch G subst_below W R K b t k a u s e [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 2)] eq_refl eq_refl (data_source G W R N H K b C t n k a u s e HI))|].
 split;[apply selected_branch;exact (data_argument G W R N H K b C t n k a u s e HI)|].
 split;[eapply above_branch;[exact HM|exact HI]|].
 split;[eapply node_branch;[exact HM|exact HP|exact HI]|].
 split;[eapply node_branch;[exact HM|exact HP|exact HI]|].
 split;[eapply node_branch;[exact HM|exact HP|exact HI]|exact tt].
Defined.
Definition at_step G W R N H K b C t
 (HM:derives G (models W R N H K b C))
 (HP:derives G (before (property W R N H K b C) t)) : derives G (at_code W R N H K b C t).
Proof.
 pose proof (push 6 (range W N C) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM;cbn [rename_term] in PM.
 pose proof (push 6 (range W N C) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_bounded G W R N H K b C
 (HM:derives G (models W R N H K b C)) : derives G (All (property W R N H K b C)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM;cbn [rename_term] in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?D _=>refine (eq_rect _ (fun A=>derives D A) _ _ (past_property W R N H K b C)) end;apply here.
Defined.
Definition bounded G W R N H K b C t n k a u s e
 (HM:derives G (models W R N H K b C))
 (HI:derives G (inputs W R N H K b C t n k a u s e)) : derives G (result K b e s u).
Proof.
 pose proof (all_elim G _ t (all_bounded G W R N H K b C HM)) as D;rewrite property_inst in D.
 exact (use_at G W R N H K b C t n k a u s e D HI).
Defined.
Definition bound G W R N H K b C t n k a u s e
 (HM:derives G (models W R N H K b C))
 (HT:derives G (ArithmeticTermNodesProgram.fact N H t s))
 (HA:derives G (ArithmeticTermNodesProgram.fact N H a b))
 (ST:derives G (fact R (Succ W) Scope [Succ n;t]))
 (SA:derives G (fact R (Succ W) Scope [n;a]))
 (HF:derives G (fact R (Succ W) Substitute [k;a;t;u]))
 (HK:derives G (Le (Add n s) K)) (HC:derives G (Le (budget K b e s) C))
 (ET:derives G (envelope e t)) (EA:derives G (envelope e a)) : derives G (result K b e s u).
Proof.
 eapply bounded;[exact HM|].
 apply and_intro;[exact HT|]. apply and_intro;[exact HA|].
 apply and_intro;[exact ST|]. apply and_intro;[exact SA|].
 apply and_intro;[exact HF|]. apply and_intro;[exact HK|].
 apply and_intro;[exact HC|]. apply and_intro;[exact ET|exact EA].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 7
 (Imp (models (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))
 (All (property (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 7 apply all_intro;apply imp_intro,all_bounded,here. Defined.
End ArithmeticSubstitutionCodeEnvelope.
Print Assumptions ArithmeticSubstitutionCodeEnvelope.bound.
Print Assumptions ArithmeticSubstitutionCodeEnvelope.universal.
