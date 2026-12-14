(** Literal sort/variable substitution branches. Decremented variables use
    the ORIGINAL numeral certificate and scope-derived bound. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticNaturalCodeEnvelope ArithmeticNumericEnvelopes ArithmeticTermNodesPositive.
Module ArithmeticSubstitutionCodeLeaves.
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
Definition copied_branch G c W R K b t k a u s e args
 (EH:head c=invoke Substitute args) (EQ:nth 2 args Zero=nth 3 args Zero)
 (HE:derives G (envelope e t)) :
 branch c G W R (Succ W) (invoke Substitute [k;a;t;u]) (result K b e s u).
Proof.
 assert (HR:derives G (result K b e s t)) by (eapply enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|exact HE]).
 pose proof (push (local_count c) W G _ HR) as PR;unfold raise in PR;rewrite result_rename in PR.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?D _=>pose proof (copied D c R (Succ W) Substitute args [k;a;t;u] 2 3 EH EQ (here _ _)) as E end.
 cbn [nth] in E;eapply result_equal;[apply eq_reflexivity|exact E|relax PR].
Defined.
Definition selected_branch G W R K b t k a u s e
 (HE:derives G (envelope e a)) :
 branch subst_selected G W R (Succ W) (invoke Substitute [k;a;t;u]) (result K b e s u).
Proof.
 assert (HR:derives G (result K b e s a)) by (eapply enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|exact HE]).
 pose proof (push 3 W G _ HR) as PR;unfold raise in PR;rewrite result_rename in PR.
 unfold branch;change (derives (matrix subst_selected R (Succ W) (invoke Substitute [k;a;t;u])::context 3 W G) (raise 3 (result K b e s u))).
 unfold raise;rewrite result_rename.
 match goal with |-derives ?D _=>pose proof (copied D subst_selected R (Succ W) Substitute
 [Var 0;Var 1;unary TVar (Var 2);Var 1] [k;a;t;u] 1 3 eq_refl eq_refl (here _ _)) as E end.
 cbn [nth] in E;eapply result_equal;[apply eq_reflexivity|exact E|relax PR].
Defined.
Definition variable G W R N H K b C t a c i s e
 (HM:derives G (models W R N H K b C))
 (HT:derives G (ArithmeticTermNodesProgram.fact N H t s))
 (HA:derives G (ArithmeticTermNodesProgram.fact N H a b))
 (HN:derives G (fact R (Succ W) Natural [c;i]))
 (HB:derives G (Le i (Add K b))) : derives G (result K b e s (unary TVar c)).
Proof.
 eapply enlarge;[|apply pair_envelope].
 - eapply transitive;[apply (ArithmeticRawExponentBudget.variable_budget G (Add K b) e b)|apply ArithmeticReplacementCodeBudget.lift_budget].
   + exact (ArithmeticTermNodesPositive.positive G N H a b (node_model G W R N H K b C HM) HA).
   + exact (ArithmeticTermNodesPositive.positive G N H t s (node_model G W R N H K b C HM) HT).
 - apply small_literal;[cbn [ArithmeticTreeCodes.tag_number];lia|apply ArithmeticNumericEnvelopes.ambient_small].
 - exact (ArithmeticNaturalCodeEnvelope.bounded G W R c i (Add K b)
   (syntax_model G W R N H K b C HM) (numeral_capacity G W R N H K b C HM) HN HB).
Defined.
Definition above_branch G W R N H K b C t n k a u s e
 (HM:derives G (models W R N H K b C))
 (HI:derives G (inputs W R N H K b C t n k a u s e)) :
 branch subst_above G W R (Succ W) (invoke Substitute [k;a;t;u]) (result K b e s u).
Proof.
 pose proof (push 5 W G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM;cbn [rename_term] in PM.
 pose proof (push 5 W G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 unfold branch;change (derives (matrix subst_above R (Succ W) (invoke Substitute [k;a;t;u])::context 5 W G) (raise 5 (result K b e s u))).
 unfold raise;rewrite result_rename.
 match goal with |-derives ?D _=>
 pose proof (argument D subst_above R (Succ W) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [k;a;t;u] 2 eq_refl (here _ _)) as EI;
 pose proof (argument D subst_above R (Succ W) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [k;a;t;u] 3 eq_refl (here _ _)) as EO;
 pose proof (premise D subst_above R (Succ W) (invoke Substitute [k;a;t;u]) 1 Natural [Var 2;Succ (Var 4)] ltac:(cbn;lia) eq_refl (here _ _)) as NI;
 pose proof (premise D subst_above R (Succ W) (invoke Substitute [k;a;t;u]) 2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as NO end.
 cbn [nth] in EI,EO.
 match goal with |-derives (?F :: ?Gs) _=>
 pose proof (under _ F _ PM) as LM;
 pose proof (under _ F _ PI) as LI;
 let D := constr:(F :: Gs) in
 pose proof (syntax_model D _ _ _ _ _ _ _ LM) as MT;
 pose proof (data_source_scope D _ _ _ _ _ _ _ _ _ _ _ _ _ _ LI) as SS;
 assert (SN:derives D (fact (up 5 R) (Succ (up 5 W)) Scope [Succ (up 5 n);unary TVar (Var 2)])) by
 (eapply two_equal;[apply eq_reflexivity|apply symmetry;exact EI|exact SS]);
 pose proof (ArithmeticScopeViews.variable_bound D (up 5 W) (up 5 R) (Succ (up 5 n)) (Var 2) (Succ (Var 4)) MT SN NI) as BI end.
 eapply result_equal;[apply eq_reflexivity|exact EO|].
 eapply variable;[exact LM|exact (data_source_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LI)|exact (data_argument_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LI)|exact NO|].
 eapply transitive;[|apply extend_right].
 eapply transitive;[apply forget_successor,reflects;exact BI|].
 eapply context_bound;exact (data_context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LI).
Defined.
End ArithmeticSubstitutionCodeLeaves.
Print Assumptions ArithmeticSubstitutionCodeLeaves.above_branch.
