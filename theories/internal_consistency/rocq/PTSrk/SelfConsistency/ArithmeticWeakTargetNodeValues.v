(** Beta extracts actual counts of the annotated body and argument; function propagation reuses the count constructor. Both fit the square of the source count. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionNodes ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackMassDegree.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetNodesSyntax ArithmeticMultiplicationOrder.
Module ArithmeticWeakTargetNodeValues.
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

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticWeakTargetNodesSyntax.ArithmeticWeakTargetNodesSyntax.
Definition left_count G C H s x y i j (IP:derives G (ArithmeticTermNodesViews.point C H s x y i j)) : derives G (Le i s).
Proof. eapply right_equality;[apply symmetry;eapply and_left;exact IP|apply successor_right,extend_right]. Defined.
Definition right_count G C H s x y i j (IP:derives G (ArithmeticTermNodesViews.point C H s x y i j)) : derives G (Le j s).
Proof. eapply right_equality;[apply symmetry;eapply and_left;exact IP|apply successor_right,extend_left]. Defined.
Definition beta_body G W R V C H K s t a u i j
 (MR:derives G (model W R (Succ W))) (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K))
 (HT:derives G (count C H t i)) (HA:derives G (count C H a j))
 (HI:derives G (Le i s)) (HJ:derives G (Le j s))
 (HF:derives G (fact R (Succ W) Substitute [Zero;a;t;u]))
 (HK:derives G (Le (square s) K)) : derives G (result C H s u).
Proof.
 assert (BI:derives G (Le (Mul i j) (square s))) by (apply ArithmeticProductComparison.monotone;assumption).
 eapply ArithmeticBoundedTermNodes.enlarge;[exact BI|].
 eapply ArithmeticSubstitutionNodes.bounded;[exact MR|exact MH|exact (source_capacity G W V C K HQ)|exact HT|exact HA|exact HF|].
 eapply transitive;[exact BI|exact HK].
Defined.
Definition beta_lambda_values G W R V C H K s A t a u d j x y
 (MR:derives G (model W R (Succ W))) (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K))
 (HA:derives G (count C H a j)) (HD:derives G (Le d s)) (HJ:derives G (Le j s))
 (HF:derives G (fact R (Succ W) Substitute [Zero;a;t;u]))
 (HK:derives G (Le (square s) K))
 (IP:derives G (ArithmeticTermNodesViews.point C H d A t x y)) : derives G (result C H s u).
Proof.
 eapply beta_body;[exact MR|exact MH|exact HQ|eapply and_right;eapply and_right;exact IP|exact HA| |exact HJ|exact HF|exact HK].
 eapply transitive;[exact (right_count G C H d A t x y IP)|exact HD].
Defined.
Definition beta_lambda G W R V C H K s A t a u d j
 (MR:derives G (model W R (Succ W))) (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K))
 (HT:derives G (count C H (binary TLam A t) d)) (HA:derives G (count C H a j))
 (HD:derives G (Le d s)) (HJ:derives G (Le j s))
 (HF:derives G (fact R (Succ W) Substitute [Zero;a;t;u]))
 (HK:derives G (Le (square s) K)) : derives G (result C H s u).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G LamNode C H A t d MH HT) as HV.
 pose proof (push 2 C G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (push 2 C G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 2 C G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 2 C G _ HA) as PHA;unfold raise in PHA;unfold count in PHA;rewrite ArithmeticTermNodesProgram.fact_rename in PHA;rewrite ?binary_rename in PHA.
 pose proof (push 2 C G _ HD) as PHD;unfold raise in PHD;cbn [rename_formula rename_term] in PHD;rewrite ?binary_rename in PHD.
 pose proof (push 2 C G _ HJ) as PHJ;unfold raise in PHJ;cbn [rename_formula rename_term] in PHJ;rewrite ?binary_rename in PHJ.
 pose proof (push 2 C G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (push 2 C G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK;rewrite ?binary_rename in PHK.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename.
 eapply beta_lambda_values;[relax PMR|relax PMH|relax PHQ|relax PHA|relax PHD|relax PHJ|relax PHF|relax PHK|apply here].
Defined.
Definition beta_values G W R V C H K s A t a u i j
 (MR:derives G (model W R (Succ W))) (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K))
 (HF:derives G (fact R (Succ W) Substitute [Zero;a;t;u]))
 (HK:derives G (Le (square s) K))
 (IP:derives G (ArithmeticTermNodesViews.point C H s (binary TLam A t) a i j)) : derives G (result C H s u).
Proof.
 eapply beta_lambda;[exact MR|exact MH|exact HQ|eapply and_left;eapply and_right;exact IP|eapply and_right;eapply and_right;exact IP| | |exact HF|exact HK].
 - exact (left_count G C H s (binary TLam A t) a i j IP).
 - exact (right_count G C H s (binary TLam A t) a i j IP).
Defined.
Definition beta G W R V C H K s A t a u
 (MR:derives G (model W R (Succ W))) (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K))
 (HT:derives G (count C H (binary TApp (binary TLam A t) a) s))
 (HF:derives G (fact R (Succ W) Substitute [Zero;a;t;u]))
 (HK:derives G (Le (square s) K)) : derives G (result C H s u).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G AppNode C H (binary TLam A t) a s MH HT) as HV.
 pose proof (push 2 C G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (push 2 C G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 2 C G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 2 C G _ HF) as PHF;unfold raise in PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (push 2 C G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK;rewrite ?binary_rename in PHK.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename.
 eapply beta_values;[relax PMR|relax PMH|relax PHQ|relax PHF|relax PHK|apply here].
Defined.
Definition function_values G W R V T C H K n t f a d g s i j
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K))
 (HP:derives G (before (property W R V T C H K) t))
 (DT:derives G (Le (Succ f) t)) (HF:derives G (weak V T n f d g))
 (HS:derives G (Le (Succ Zero) s))
 (BO:derives G (Le (binary TApp g a) V)) (HK:derives G (Le (square s) K))
 (IP:derives G (ArithmeticTermNodesViews.point C H s f a i j)) :
 derives G (result C H s (binary TApp g a)).
Proof.
 pose proof (left_count G C H s f a i j IP) as BI.
 pose proof (and_left _ _ _ IP) as ES.
 assert (EX:derives G (Eq (Mul (Succ (Add i j)) s) (square s))) by (apply multiplication_left,symmetry;exact ES).
 eapply ArithmeticBoundedTermNodes.enlarge;[eapply right_equality;[exact EX|apply reflexive]|].
 eapply (ArithmeticReplacementNodeAssembly.node G C H AppNode g a i j s).
 - exact MH.
 - exact HS.
 - eapply left_equality;[apply query_equal;[apply eq_reflexivity|apply symmetry;exact EX]|].
   eapply output_head;[exact HQ|exact BO|exact HK].
 - eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticMultiplicationOrder.right_monotone;exact BI|].
   eapply prior;[exact HP|exact DT|eapply and_left;eapply and_right;exact IP|exact HF|].
   eapply transitive;[apply square_monotone;exact BI|exact HK].
 - eapply ArithmeticBoundedTermNodes.introduce;[apply ArithmeticReadbackMassDegree.factor_right;exact HS|eapply and_right;eapply and_right;exact IP].
Defined.
Definition function G W R V T C H K n t f a d g s
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (capacity W V C K))
 (HP:derives G (before (property W R V T C H K) t))
 (DT:derives G (Le (Succ f) t)) (HF:derives G (weak V T n f d g))
 (HT:derives G (count C H (binary TApp f a) s))
 (BO:derives G (Le (binary TApp g a) V)) (HK:derives G (Le (square s) K)) :
 derives G (result C H s (binary TApp g a)).
Proof.
 pose proof (ArithmeticTermNodesPositive.positive G C H (binary TApp f a) s MH HT) as HS.
 pose proof (ArithmeticTermNodesViews.node_view G AppNode C H f a s MH HT) as HV.
 pose proof (push 2 C G _ MH) as PMH;unfold raise in PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH.
 pose proof (push 2 C G _ HQ) as PHQ;unfold raise in PHQ;rewrite capacity_rename in PHQ.
 pose proof (push 2 C G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 2 C G _ DT) as PDT;unfold raise in PDT;cbn [rename_formula rename_term] in PDT;rewrite ?binary_rename in PDT.
 pose proof (push 2 C G _ HF) as PHF;unfold raise in PHF;rewrite weak_rename in PHF.
 pose proof (push 2 C G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula rename_term] in PHS;rewrite ?binary_rename in PHS.
 pose proof (push 2 C G _ BO) as PBO;unfold raise in PBO;cbn [rename_formula rename_term] in PBO;rewrite ?binary_rename in PBO.
 pose proof (push 2 C G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK;rewrite ?binary_rename in PHK.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename,binary_rename.
 eapply function_values;[relax PMH|relax PHQ|relax PHP|relax PDT|relax PHF|relax PHS|relax PBO|relax PHK|apply here].
Defined.

End ArithmeticWeakTargetNodeValues.
