(** Both annotated children use the same bounded input-code induction.
    Their exponents may differ; the parent reserve pays for the binder lift. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticScopedNodeWitness.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeBudget ArithmeticRawExponentBudget
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeBudget ArithmeticEnvironmentCodeEnvelope
 ArithmeticEnvironmentMapScopeSyntax ArithmeticEnvironmentMapScope ArithmeticEnvironmentNodesPreservation ArithmeticEnvironmentLookupReconstruction ArithmeticReplacementNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeSetup.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeReserves ArithmeticTermNodesPositive.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeSyntax.
Module ArithmeticReplacementCodeNodes.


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

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticEnvironmentCodeSyntax.ArithmeticEnvironmentCodeSyntax.
Import ArithmeticReplacementCodeSetup.ArithmeticReplacementCodeSetup.
Import ArithmeticReplacementCodeReserves.ArithmeticReplacementCodeReserves.
Import ArithmeticReplacementCodeSyntax.ArithmeticReplacementCodeSyntax.

Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition node_values G P U K L C q t n l E F a b x y d i j e f
 (HM:derives G (models P U K L C)) (HP:derives G (before (property P U K L C) t))
 (DA:derives G (Le (Succ a) t)) (DB:derives G (Le (Succ b) t))
 (HI:derives G (inputs P U K L C (binary (tag q) a b) n l E (binary (tag q) x y) d e))
 (FA:derives G (replacement P U n E a x)) (FB:derives G (replacement P U (next q n) F b y))
 (FS:derives G (scoped P (next q n) (next q l) F)) (FL:derives G (listed P F)) (FE:derives G (envelope f F))
 (EF:derives G (Le e f)) (FF:derives G (Le f (ArithmeticReplacementCodeBudget.gain (cost P K L) e)))
 (IP:derives G (ArithmeticTermNodesViews.point (node_bound P) (node_table P) d a b i j)) :
 derives G (result P K L e d (binary (tag q) x y)).
Proof.
 pose proof (and_left _ _ _ IP) as ES.
 pose proof (data_reserves G P U K L C _ n l E _ d e HI) as HR.
 pose proof (reserves_count G P K L C n l d (Succ (Add i j)) e ES HR) as RR.
 eapply result_equal;[apply symmetry;exact ES|apply eq_reflexivity|].
 eapply ArithmeticReplacementCodeBudget.node;[apply ArithmeticReplacementCodeBudget.lift_cost_small|exact FF| |].
 - eapply use_at;[eapply prior_value;[exact HP|exact DA]|].
   apply and_intro;[exact (data_scope G P U K L C _ n l E _ d e HI)|].
   apply and_intro;[exact (data_list G P U K L C _ n l E _ d e HI)|].
   apply and_intro;[eapply and_left;eapply and_right;exact IP|].
   apply and_intro;[exact FA|].
   apply and_intro;[eapply first_reserves;exact RR|].
   apply and_intro;[exact (data_environment G P U K L C _ n l E _ d e HI)|].
   eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,first_bound|exact (data_source G P U K L C _ n l E _ d e HI)].
 - eapply use_at;[eapply prior_value;[exact HP|exact DB]|].
   apply and_intro;[exact FS|].
   apply and_intro;[exact FL|].
   apply and_intro;[eapply and_right;eapply and_right;exact IP|].
   apply and_intro;[exact FB|].
   apply and_intro;[eapply second_reserves;[exact FF|exact RR]|].
   apply and_intro;[exact FE|].
   eapply enlarge;[exact EF|].
   eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,second_bound|exact (data_source G P U K L C _ n l E _ d e HI)].
Defined.
Definition node_result G P U K L C q t n l E F a b x y d e f
 (HM:derives G (models P U K L C)) (HP:derives G (before (property P U K L C) t))
 (DA:derives G (Le (Succ a) t)) (DB:derives G (Le (Succ b) t))
 (HI:derives G (inputs P U K L C (binary (tag q) a b) n l E (binary (tag q) x y) d e))
 (FA:derives G (replacement P U n E a x)) (FB:derives G (replacement P U (next q n) F b y))
 (FS:derives G (scoped P (next q n) (next q l) F)) (FL:derives G (listed P F)) (FE:derives G (envelope f F))
 (EF:derives G (Le e f)) (FF:derives G (Le f (ArithmeticReplacementCodeBudget.gain (cost P K L) e))) :
 derives G (result P K L e d (binary (tag q) x y)).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G q (node_bound P) (node_table P) a b d
 (node_model G (worker P U) (worker_models G P U K L C HM)) (data_count G P U K L C _ n l E _ d e HI)) as HV.
 pose proof (push 2 (node_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM;cbn [rename_term] in PHM.
 pose proof (push 2 (node_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [rename_term] in PHP.
 pose proof (push 2 (node_bound P) G _ DA) as PDA;unfold raise in PDA;cbn [rename_formula] in PDA;cbn [rename_term] in PDA.
 pose proof (push 2 (node_bound P) G _ DB) as PDB;unfold raise in PDB;cbn [rename_formula] in PDB;cbn [rename_term] in PDB.
 pose proof (push 2 (node_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inputs_rename,!binary_rename in PHI;cbn [rename_term] in PHI.
 pose proof (push 2 (node_bound P) G _ FA) as PFA;unfold raise in PFA;rewrite replacement_rename in PFA;cbn [rename_term] in PFA.
 pose proof (push 2 (node_bound P) G _ FB) as PFB;unfold raise in PFB;rewrite replacement_rename,next_rename in PFB;cbn [rename_term] in PFB.
 pose proof (push 2 (node_bound P) G _ FS) as PFS;unfold raise in PFS;rewrite scoped_rename,!next_rename in PFS;cbn [rename_term] in PFS.
 pose proof (push 2 (node_bound P) G _ FL) as PFL;unfold raise in PFL;rewrite listed_rename in PFL;cbn [rename_term] in PFL.
 pose proof (push 2 (node_bound P) G _ FE) as PFE;unfold raise in PFE;rewrite envelope_rename in PFE;cbn [rename_term] in PFE.
 pose proof (push 2 (node_bound P) G _ EF) as PEF;unfold raise in PEF;cbn [rename_formula] in PEF;cbn [rename_term] in PEF.
 pose proof (push 2 (node_bound P) G _ FF) as PFF;unfold raise in PFF;cbn [rename_formula] in PFF;rewrite ArithmeticReplacementCodeBudget.gain_rename,cost_rename in PFF;cbn [rename_term] in PFF.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename,binary_rename.
 eapply node_values;[relax PHM|relax PHP|relax PDA|relax PDB|relax PHI|relax PFA|relax PFB|relax PFS|relax PFL|relax PFE|relax PEF|relax PFF|apply here].
Defined.
Definition binder_result G P U K L C (lam:bool) t n l E F a b x y d e
 (HM:derives G (models P U K L C)) (HP:derives G (before (property P U K L C) t))
 (DA:derives G (Le (Succ a) t)) (DB:derives G (Le (Succ b) t))
 (HI:derives G (inputs P U K L C (binary (if lam then TLam else TPi) a b) n l E (binary (if lam then TLam else TPi) x y) d e))
 (FA:derives G (replacement P U n E a x))
 (FB:derives G (replacement P U (Succ n) (binary GExtend F (unary TVar (nc 0))) b y))
 (FM:derives G (ArithmeticRawReplacementProgram.fact U (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Map [E;F])) :
 derives G (result P K L e d (binary (if lam then TLam else TPi) x y)).
Proof.
 pose proof (worker_models G P U K L C HM) as HW.
 pose proof (data_scope G P U K L C _ n l E _ d e HI) as HS.
 pose proof (data_list G P U K L C _ n l E _ d e HI) as HL.
 pose proof (data_reserves G P U K L C _ n l E _ d e HI) as HR.
 pose proof (data_environment G P U K L C _ n l E _ d e HI) as HE.
 pose proof (lift_envelope G P U K L C n l d e E F HM HS HL FM HR HE) as FE.
 pose proof (ArithmeticTermNodesPositive.positive G (node_bound P) (node_table P) _ d (node_model G (worker P U) HW) (data_count G P U K L C _ n l E _ d e HI)) as HD.
 pose proof (lift_scoped G P U K L C n l d e E F HM HS FM HD HR FE) as FS.
 assert (FL:derives G (listed P (binary GExtend F (unary TVar (nc 0))))).
 { eapply (ArithmeticEnvironmentNodesPreservation.lift _ (worker P U));[exact HW|exact HL|exact FM|].
   apply reflects;exact (ArithmeticCheckerFacts.field_bound G U (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ n;binary GExtend F (unary TVar (nc 0));b;y] 1 FB). }
 destruct lam;[eapply (node_result _ _ _ _ _ _ LamNode)|eapply (node_result _ _ _ _ _ _ PiNode)];
 [exact HM|exact HP|exact DA|exact DB|exact HI|exact FA|exact FB|exact FS|exact FL|exact FE|apply ArithmeticReplacementCodeBudget.input_lower|apply reflexive|
 exact HM|exact HP|exact DA|exact DB|exact HI|exact FA|exact FB|exact FS|exact FL|exact FE|apply ArithmeticReplacementCodeBudget.input_lower|apply reflexive].
Defined.
End ArithmeticReplacementCodeNodes.
Print Assumptions ArithmeticReplacementCodeNodes.node_result.
Print Assumptions ArithmeticReplacementCodeNodes.binder_result.
