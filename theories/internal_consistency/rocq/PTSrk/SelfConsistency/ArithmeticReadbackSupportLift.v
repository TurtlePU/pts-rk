(** Construct the fresh variable certificate and its small accepted
    mass, then lift the pointwise environment. Only original numeric/scope
    and readback query capacities are explicit; no fresh readback is supplied. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportShiftSetup.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportShiftValues.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportShift
 ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticReadbackConstructors
 ArithmeticReadbackMassConstructors ArithmeticNumeralDeductions ArithmeticExponentLaws
 ArithmeticNumeralExponent ArithmeticTreeCodes.
Module ArithmeticReadbackSupportLift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticReadbackSupportShiftSetup.ArithmeticReadbackSupportShiftSetup.
Definition fresh:=unary TVar Zero.
Definition fresh_certificate:=unary CVar (atom TVar).
Definition fresh_mass:=ArithmeticReadbackMassConstructors.unary_mass (Succ (atom CVar)) (Succ (atom TVar)).
Definition lifted E:=binary GExtend E fresh.
Definition fresh_small G : derives G (Le fresh_mass (ArithmeticTreeCodes.numeral 256)).
Proof.
 change (derives G (Le (Succ (Add (ArithmeticTreeCodes.numeral 22) (ArithmeticTreeCodes.numeral 6))) (ArithmeticTreeCodes.numeral 256))).
 eapply left_equality;[apply symmetry,successor,ArithmeticNumeralDeductions.add|].
 change (derives G (Le (ArithmeticTreeCodes.numeral 29) (ArithmeticTreeCodes.numeral 256))).
 apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition fresh_budget G l (HL:derives G (Le (ArithmeticTreeCodes.numeral 8) l)) : derives G (Le fresh_mass (Exp l)).
Proof.
 eapply transitive;[apply fresh_small|].
 eapply left_equality;[exact (ArithmeticNumeralExponent.power 8 G)|].
 apply ArithmeticExponentLaws.monotone;exact HL.
Defined.
Definition fresh_entry G C H W R V T n b
 (MH:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ W) T (Succ V)))
 (BB:derives G (Le b (mass_limit C))) (BS:derives G (Le fresh_mass b))
 (CN:derives G (Le (invoke Natural [Zero;Zero]) W))
 (CS:derives G (Le (invoke Scope [Succ n;fresh]) W))
 (CA:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [Succ n;fresh;atom TVar;fresh]) V))
 (CR:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [Succ n;fresh;fresh_certificate;fresh]) V)) :
 derives G (ArithmeticReadbackSupportSyntax.certificate C H V T (Succ n) fresh fresh b).
Proof.
 assert (SM:derives G (Le fresh_mass (mass_limit C))) by (eapply transitive;[exact BS|exact BB]).
 assert (MC:derives G (ArithmeticCertificateMassProgram.fact (carrier C) H fresh_certificate fresh_mass)).
 { apply ArithmeticReadbackMassConstructors.new_unary;[exact MH| |exact SM].
   apply ArithmeticReadbackMassConstructors.tag_fact;[exact MH|].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_right|exact SM]. }
 assert (SC:derives G (fact R (Succ W) Scope [Succ n;fresh])).
 { eapply (ArithmeticScopeConstructors.leaf G true W R (Succ n) Zero Zero);
   [exact MR|exact (ArithmeticNumericConstructors.zero G W R MR CN)|apply successor_monotone,zero|exact CS]. }
 eapply ArithmeticReadbackSupportSyntax.from_supported;[exact MH|exact BB|exact BS|].
 apply and_intro;[exact MC|].
 eapply ArithmeticReadbackConstructors.atomic;[exact MT| |exact CR].
 exact (ArithmeticReadbackConstructors.leaf G true V R (Succ W) T (Succ n) Zero MT SC CA).
Defined.
Definition lift G P n k E F b D Q
 (HM:derives G (conditions P)) (HE:derives G (source P n k E F b))
 (HD:derives G (mapped P E D)) (HQ:derives G (mapped P F Q))
 (HO:derives G (post P n k E F b D Q))
 (BS:derives G (Le fresh_mass b))
 (CN:derives G (Le (invoke Natural [Zero;Zero]) (target_bound P)))
 (CS:derives G (Le (invoke Scope [Succ n;fresh]) (target_bound P)))
 (CA:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [Succ n;fresh;atom TVar;fresh]) (output_bound P)))
 (CR:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [Succ n;fresh;fresh_certificate;fresh]) (output_bound P))) :
 derives G (target P (Succ n) (Succ k) (lifted D) (lifted Q) b).
Proof.
 eapply ArithmeticReadbackSupportEnvironment.extension;[exact (map_model G P HM)| |].
 - exact (ArithmeticReadbackSupportShift.shift G P n k E F b D Q HM HE HD HQ HO).
 - exact (fresh_entry G (mass_resource P) (mass_table P) (target_bound P) (target_table P)
   (output_bound P) (output_table P) n b (mass_model G P HM) (target_model G P HM)
   (output_model G P HM) (post_budget G P n k E F b D Q HO) BS CN CS CA CR).
Defined.
End ArithmeticReadbackSupportLift.
Print Assumptions ArithmeticReadbackSupportLift.fresh_entry.
Print Assumptions ArithmeticReadbackSupportLift.lift.
