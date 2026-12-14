(** Supported entries retain their actual small mass under fixed-model
    shift. Initial code-bounded readbacks receive opaque masses only once. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticUniformReadbackShift ArithmeticReadbackRecoveryBounds ArithmeticFactTransport
 ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackLookup
 ArithmeticEnvironmentReadbackLookupSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportEntry.
Module ArithmeticReadbackSupportInitial.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.

Definition initialize G C H V T M A W R Y J n k E F b d
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MA:derives G (ArithmeticHereditaryFacts.model M R (Succ W) A (Succ M)))
 (MJ:derives G (ArithmeticEnvironmentReadbackProgram.model Y T (Succ V) J (Succ Y)))
 (BB:derives G (Le b (mass_limit C))) (BD:derives G (Le (Succ d) b))
 (HE:derives G (ArithmeticEnvironmentReadbackProgram.fact J (Succ Y) n E F d)) :
 derives G (environment C H V T M A n k E F b).
Proof.
 pose proof (push 3 M G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;cbn [rename_formula] in PHM;rewrite ArithmeticCertificateMassProgram.model_rename,carrier_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 3 M G _ MA) as PMA;unfold ArithmeticQuantifierBlocks.raise in PMA;cbn [rename_formula] in PMA;rewrite ArithmeticHereditaryFacts.model_rename in PMA;cbn [map rename_term] in PMA.
 pose proof (push 3 M G _ MJ) as PMJ;unfold ArithmeticQuantifierBlocks.raise in PMJ;cbn [rename_formula] in PMJ;rewrite ArithmeticEnvironmentReadbackProgram.model_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (push 3 M G _ BB) as PBB;unfold ArithmeticQuantifierBlocks.raise in PBB;cbn [rename_formula] in PBB;cbn [map rename_term] in PBB.
 pose proof (push 3 M G _ BD) as PBD;unfold ArithmeticQuantifierBlocks.raise in PBD;cbn [rename_formula] in PBD;cbn [map rename_term] in PBD.
 pose proof (push 3 M G _ HE) as PHE;unfold ArithmeticQuantifierBlocks.raise in PHE;cbn [rename_formula] in PHE;rewrite ArithmeticEnvironmentReadbackProgram.fact_rename in PHE;cbn [map rename_term] in PHE.
 unfold environment;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold point.
 do 3 apply imp_intro.
 eapply ArithmeticReadbackSupportEntry.initial_value;
 [relax PHM|relax PMA|relax PMJ|relax PBB|relax PBD|relax PHE|apply under;apply here|apply here].
Defined.
End ArithmeticReadbackSupportInitial.
Print Assumptions ArithmeticReadbackSupportInitial.initialize.
