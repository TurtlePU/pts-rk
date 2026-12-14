(** Beta code envelopes use actual annotated body/argument counts. The
    argument's count specializes the already-proved substitution theorem. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticSubstitutionCodeEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSetup ArithmeticWeakTargetNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSyntax ArithmeticWeakTargetNodeValues.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup.
Module ArithmeticOriginalStepCodeBeta.
Import ArithmeticWeakTargetCodeSetup.ArithmeticWeakTargetCodeSetup.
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
Import ArithmeticOriginalStepCodeSetup.ArithmeticOriginalStepCodeSetup.
Import ArithmeticOriginalStepCodeSyntax.ArithmeticOriginalStepCodeSyntax.
Definition beta_body G W R V T N H K S C z n  u s e t a i j
 (HM:derives G (models W R V T N H K S C))
 (HI:derives G (inputs W R V T N H K S C z n  u s e))
 (HT:derives G (ArithmeticTermNodesProgram.fact N H t i))
 (HA:derives G (ArithmeticTermNodesProgram.fact N H a j))
 (BI:derives G (Le i s)) (BJ:derives G (Le j s))
 (ST:derives G (fact R (Succ W) Scope [Succ n;t]))
 (SA:derives G (fact R (Succ W) Scope [n;a]))
 (FS:derives G (fact R (Succ W) Substitute [Zero;a;t;u]))
 (ET:derives G (envelope e t)) (EA:derives G (envelope e a)) : derives G (result K S e s u).
Proof.
 assert (JS:derives G (Le j S)) by (eapply transitive;[exact BJ|exact (data_ceiling G W R V T N H K S C z n  u s e HI)]).
 pose proof (budget_monotone G K j S e i s JS BI) as EB.
 eapply enlarge;[exact EB|].
 eapply ArithmeticSubstitutionCodeEnvelope.bound.
 - exact (narrow G W R N H K S C j (raw_models G W R V T N H K S C HM) JS).
 - exact HT.
 - exact HA.
 - exact ST.
 - exact SA.
 - exact FS.
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact BI|exact (data_context G W R V T N H K S C z n  u s e HI)].
 - eapply transitive;[exact EB|exact (data_reserve G W R V T N H K S C z n  u s e HI)].
 - exact ET.
 - exact EA.
Defined.
Definition beta_lambda_values G W R V T N H K S C z n  u s e A t a r j x y
 (HM:derives G (models W R V T N H K S C))
 (HI:derives G (inputs W R V T N H K S C z n  u s e))
 (HA:derives G (ArithmeticTermNodesProgram.fact N H a j))
 (BR:derives G (Le r s))
 (BJ:derives G (Le j s))
 (ST:derives G (fact R (Succ W) Scope [Succ n;t]))
 (SA:derives G (fact R (Succ W) Scope [n;a]))
 (FS:derives G (fact R (Succ W) Substitute [Zero;a;t;u]))
 (ET:derives G (envelope e t))
 (EA:derives G (envelope e a))
 (IP:derives G (ArithmeticTermNodesViews.point N H r A t x y)) : derives G (result K S e s u).
Proof.
 eapply beta_body;[exact HM|exact HI|eapply and_right;eapply and_right;exact IP|exact HA| |exact BJ|exact ST|exact SA|exact FS|exact ET|exact EA].
 eapply transitive;[exact (ArithmeticWeakTargetNodeValues.right_count G N H r A t x y IP)|exact BR].
Defined.
Definition beta_lambda G W R V T N H K S C z n  u s e A t a r j
 (HM:derives G (models W R V T N H K S C))
 (HI:derives G (inputs W R V T N H K S C z n  u s e))
 (HA:derives G (ArithmeticTermNodesProgram.fact N H a j))
 (BR:derives G (Le r s))
 (BJ:derives G (Le j s))
 (ST:derives G (fact R (Succ W) Scope [Succ n;t]))
 (SA:derives G (fact R (Succ W) Scope [n;a]))
 (FS:derives G (fact R (Succ W) Substitute [Zero;a;t;u]))
 (ET:derives G (envelope e t))
 (EA:derives G (envelope e a))
 (HT:derives G (ArithmeticTermNodesProgram.fact N H (binary TLam A t) r)) : derives G (result K S e s u).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G LamNode N H A t r
  (node_model G W R N H K S C (raw_models G W R V T N H K S C HM)) HT) as HV.
 pose proof (push 2 N G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 2 N G _ HI) as PHI;unfold raise in PHI;rewrite inputs_rename in PHI;cbn [rename_term] in PHI.
 pose proof (push 2 N G _ HA) as PHA;unfold raise in PHA;rewrite ArithmeticTermNodesProgram.fact_rename in PHA;cbn [rename_term] in PHA.
 pose proof (push 2 N G _ BR) as PBR;unfold raise in PBR;cbn [rename_formula] in PBR;cbn [rename_term] in PBR.
 pose proof (push 2 N G _ BJ) as PBJ;unfold raise in PBJ;cbn [rename_formula] in PBJ;cbn [rename_term] in PBJ.
 pose proof (push 2 N G _ ST) as PST;unfold raise in PST;rewrite fact_rename in PST;cbn [map] in PST;cbn [rename_term] in PST.
 pose proof (push 2 N G _ SA) as PSA;unfold raise in PSA;rewrite fact_rename in PSA;cbn [map] in PSA;cbn [rename_term] in PSA.
 pose proof (push 2 N G _ FS) as PFS;unfold raise in PFS;rewrite fact_rename in PFS;cbn [map] in PFS;cbn [rename_term] in PFS.
 pose proof (push 2 N G _ ET) as PET;unfold raise in PET;rewrite envelope_rename in PET;cbn [rename_term] in PET.
 pose proof (push 2 N G _ EA) as PEA;unfold raise in PEA;rewrite envelope_rename in PEA;cbn [rename_term] in PEA.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename.
 eapply beta_lambda_values;[relax PHM|relax PHI|relax PHA|relax PBR|relax PBJ|relax PST|relax PSA|relax PFS|relax PET|relax PEA|apply here].
Defined.
Definition beta_values G W R V T N H K S C z n  u s e A t a r j
 (HM:derives G (models W R V T N H K S C))
 (HI:derives G (inputs W R V T N H K S C z n  u s e))
 (ST:derives G (fact R (Succ W) Scope [Succ n;t]))
 (SA:derives G (fact R (Succ W) Scope [n;a]))
 (FS:derives G (fact R (Succ W) Substitute [Zero;a;t;u]))
 (ET:derives G (envelope e t))
 (EA:derives G (envelope e a))
 (IP:derives G (ArithmeticTermNodesViews.point N H s (binary TLam A t) a r j)) : derives G (result K S e s u).
Proof.
 eapply beta_lambda;[exact HM|exact HI|eapply and_right;eapply and_right;exact IP| | |exact ST|exact SA|exact FS|exact ET|exact EA|eapply and_left;eapply and_right;exact IP].
 - exact (ArithmeticWeakTargetNodeValues.left_count G N H s (binary TLam A t) a r j IP).
 - exact (ArithmeticWeakTargetNodeValues.right_count G N H s (binary TLam A t) a r j IP).
Defined.
Definition beta G W R V T N H K S C n  u s e A t a
 (HM:derives G (models W R V T N H K S C))
 (HI:derives G (inputs W R V T N H K S C (binary TApp (binary TLam A t) a) n  u s e))
 (FS:derives G (fact R (Succ W) Substitute [Zero;a;t;u])) : derives G (result K S e s u).
Proof.
 pose proof (data_source_scope G W R V T N H K S C _ n  u s e HI) as SS.
 pose proof (syntax_model G W R N H K S C (raw_models G W R V T N H K S C HM)) as MR.
 pose proof (ArithmeticScopeViews.node_children G AppNode W R n (binary TLam A t) a MR SS) as SC.
 pose proof (ArithmeticScopeViews.node_children G LamNode W R n A t MR (and_left _ _ _ SC)) as LC.
 pose proof (and_right _ _ _ LC) as ST.
 pose proof (and_right _ _ _ SC) as SA.
 pose proof (data_source G W R V T N H K S C _ n  u s e HI) as ES.
 assert (ET:derives G (envelope e t)).
 { eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor;exact (ArithmeticBinaryConstructors.second_bound G TLam A t)|].
   eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor;exact (ArithmeticBinaryConstructors.first_bound G TApp (binary TLam A t) a)|exact ES]. }
 assert (EA:derives G (envelope e a)).
 { eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor;exact (ArithmeticBinaryConstructors.second_bound G TApp (binary TLam A t) a)|exact ES]. }
 pose proof (ArithmeticTermNodesViews.node_view G AppNode N H (binary TLam A t) a s
  (node_model G W R N H K S C (raw_models G W R V T N H K S C HM)) (data_source_count G W R V T N H K S C _ n  u s e HI)) as HV.
 pose proof (push 2 N G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 2 N G _ HI) as PHI;unfold raise in PHI;rewrite inputs_rename in PHI;cbn [rename_term] in PHI.
 pose proof (push 2 N G _ ST) as PST;unfold raise in PST;rewrite fact_rename in PST;cbn [map] in PST;cbn [rename_term] in PST.
 pose proof (push 2 N G _ SA) as PSA;unfold raise in PSA;rewrite fact_rename in PSA;cbn [map] in PSA;cbn [rename_term] in PSA.
 pose proof (push 2 N G _ FS) as PFS;unfold raise in PFS;rewrite fact_rename in PFS;cbn [map] in PFS;cbn [rename_term] in PFS.
 pose proof (push 2 N G _ ET) as PET;unfold raise in PET;rewrite envelope_rename in PET;cbn [rename_term] in PET.
 pose proof (push 2 N G _ EA) as PEA;unfold raise in PEA;rewrite envelope_rename in PEA;cbn [rename_term] in PEA.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename.
 eapply beta_values;[relax PHM|relax PHI|relax PST|relax PSA|relax PFS|relax PET|relax PEA|apply here].
Defined.
End ArithmeticOriginalStepCodeBeta.
Print Assumptions ArithmeticOriginalStepCodeBeta.beta.
