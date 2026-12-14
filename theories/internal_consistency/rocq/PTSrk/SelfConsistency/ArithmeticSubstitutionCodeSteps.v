(** Actual original substitution clauses preserve the affine code reserve.
    Binder links derive their scope, count and envelope in the fixed models. *)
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
Module ArithmeticSubstitutionCodeSteps.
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
Definition changed q K b e:=match q with AppNode=>e|_=>ArithmeticReplacementCodeBudget.gain (cost K b) e end.
Definition changed_lower G q K b e : derives G (Le e (changed q K b e)).
Proof. destruct q;[apply ArithmeticReplacementCodeBudget.input_lower|apply ArithmeticReplacementCodeBudget.input_lower|apply reflexive]. Defined.
Definition changed_upper G q K b e : derives G (Le (changed q K b e) (ArithmeticReplacementCodeBudget.gain (cost K b) e)).
Proof. destruct q;[apply reflexive|apply reflexive|apply ArithmeticReplacementCodeBudget.input_lower]. Defined.
Definition linked G W R N H K b C q t n k a u s e a'
 (HM:derives G (models W R N H K b C))
 (HI:derives G (inputs W R N H K b C t n k a u s e))
 (HL:derives G (link q R (Succ W) a a')) :
 derives G (And (ArithmeticTermNodesProgram.fact N H a' b)
  (And (fact R (Succ W) Scope [next q n;a']) (envelope (changed q K b e) a'))).
Proof.
 pose proof (data_argument_count G W R N H K b C t n k a u s e HI) as HA.
 pose proof (data_argument_scope G W R N H K b C t n k a u s e HI) as HS.
 pose proof (data_argument G W R N H K b C t n k a u s e HI) as HE.
 pose proof (data_context G W R N H K b C t n k a u s e HI) as HK.
 pose proof (data_reserve G W R N H K b C t n k a u s e HI) as HC.
 pose proof (ArithmeticTermNodesPositive.positive G N H t s (node_model G W R N H K b C HM)
  (data_source_count G W R N H K b C t n k a u s e HI)) as SP.
 destruct q;cbn [link next changed] in *.
 - pose proof (lifted_code G W R N H K b C n a a' e s HM HA HS HL HK HE) as LE.
   apply and_intro;[exact (lifted_count G W R N H K b C a a' HM HA HL)|].
   apply and_intro;[exact (lifted_scope G W R N H K b C n a a' e s HM HS HL SP HK HC LE)|exact LE].
 - pose proof (lifted_code G W R N H K b C n a a' e s HM HA HS HL HK HE) as LE.
   apply and_intro;[exact (lifted_count G W R N H K b C a a' HM HA HL)|].
   apply and_intro;[exact (lifted_scope G W R N H K b C n a a' e s HM HS HL SP HK HC LE)|exact LE].
 - apply and_intro;[eapply ArithmeticTermNodesBounds.transport;[exact HL|apply eq_reflexivity|exact HA]|].
   apply and_intro;[eapply two_equal;[apply eq_reflexivity|exact HL|exact HS]|].
   eapply left_equality;[apply addition_left;exact HL|exact HE].
Defined.
Definition node_branch G q W R N H K b C t n k a u s e
 (HM:derives G (models W R N H K b C))
 (HP:derives G (before (property W R N H K b C) t))
 (HI:derives G (inputs W R N H K b C t n k a u s e)) :
 branch (clause q) G W R (Succ W) (invoke Substitute [k;a;t;u]) (result K b e s u).
Proof.
 pose proof (push (local_count (clause q)) W G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM;cbn [rename_term] in PM.
 pose proof (push (local_count (clause q)) W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push (local_count (clause q)) W G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?D _=>
 pose proof (argument D (clause q) R (Succ W) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;a;t;u] 0 (head_exact q) (here _ _)) as EK;
 pose proof (argument D (clause q) R (Succ W) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;a;t;u] 1 (head_exact q) (here _ _)) as EA;
 pose proof (argument D (clause q) R (Succ W) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;a;t;u] 2 (head_exact q) (here _ _)) as EI;
 pose proof (argument D (clause q) R (Succ W) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [k;a;t;u] 3 (head_exact q) (here _ _)) as EO;
 pose proof (first_premise D q R (Succ W) (invoke Substitute [k;a;t;u]) (here _ _)) as FX;
 pose proof (second_premise D q R (Succ W) (invoke Substitute [k;a;t;u]) (here _ _)) as FY;
 pose proof (link_premise D q R (Succ W) (invoke Substitute [k;a;t;u]) (here _ _)) as FL end.
 cbn [nth] in EK,EA,EI,EO.
 set (d:=local_count (clause q)) in *.
 match goal with |-derives ?D _=>
 assert (CI:derives D (inputs (up d W) (up d R) (up d N) (up d H) (up d K) (up d b) (up d C)
  (binary (tag q) (Var 2) (Var 3)) (up d n) (Var 0) (Var 1) (binary (tag q) (Var 4) (Var 5)) (up d s) (up d e))) by
 (eapply inputs_t;[apply symmetry;exact EI|eapply inputs_k;[apply symmetry;exact EK|eapply inputs_a;[apply symmetry;exact EA|eapply inputs_u;[apply symmetry;exact EO|relax PI]]]]);
 pose proof (linked D (up d W) (up d R) (up d N) (up d H) (up d K) (up d b) (up d C) q _ (up d n) (Var 0) (Var 1) _ (up d s) (up d e) (replacement q) (under _ _ _ PM) CI FL) as LC end.
 eapply result_equal;[apply eq_reflexivity|exact EO|].
 eapply ArithmeticSubstitutionCodeNodes.node_result;
 [relax PM|relax PP| | |exact CI|exact FX|exact FY|eapply and_left;exact LC|eapply and_left;eapply and_right;exact LC|eapply and_right;eapply and_right;exact LC|apply changed_lower|apply changed_upper].
 - eapply right_equality;[exact EI|apply first_bound].
 - eapply right_equality;[exact EI|apply second_bound].
Defined.
End ArithmeticSubstitutionCodeSteps.
Print Assumptions ArithmeticSubstitutionCodeSteps.linked.
Print Assumptions ArithmeticSubstitutionCodeSteps.node_branch.
