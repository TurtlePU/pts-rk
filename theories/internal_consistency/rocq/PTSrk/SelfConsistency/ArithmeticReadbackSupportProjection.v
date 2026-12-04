(** Extract supported heads and tails from actual matching lookups.
    Numeric head capacities reconstruct the parent lookups; no supplied entry
    or target readback replaces the pointwise invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
Module ArithmeticReadbackSupportProjection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Definition head_limit L:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [L;L;L].
Lemma head_limit_rename L f : rename_term f (head_limit L)=head_limit (rename_term f L).
Proof. unfold head_limit,ArithmeticHereditaryProgram.query;rewrite invoke_rename;reflexivity. Qed.
Definition lookup_head G M L E i t
 (HC:derives G (Le (head_limit L) M)) (HE:derives G (Le E L))
 (HI:derives G (Le i L)) (HT:derives G (Le t L)) : derives G
 (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [E;i;t]) M).
Proof.
 eapply transitive;[|exact HC].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HE|]].
 apply pair_monotone;[exact HI|apply pair_monotone;[exact HT|apply reflexive]].
Defined.
Definition head G C H V T M A R d L n k E F a v b
 (MA:derives G (ArithmeticHereditaryFacts.model M R d A (Succ M)))
 (HC:derives G (Le (head_limit L) M))
 (BE:derives G (Le (binary GExtend E a) L))
 (BF:derives G (Le (binary GExtend F v) L))
 (HE:derives G (environment C H V T M A n (Succ k) (binary GExtend E a) (binary GExtend F v) b)) :
 derives G (certificate C H V T n a v b).
Proof.
 eapply use_environment;[exact HE|apply successor_monotone,zero| |].
 - eapply ArithmeticHereditaryConstructors.get_zero;[exact MA|].
   apply (lookup_head G M L);[exact HC|exact BE|apply zero|].
   eapply transitive;[apply forget_successor,second_bound|exact BE].
 - eapply ArithmeticHereditaryConstructors.get_zero;[exact MA|].
   apply (lookup_head G M L);[exact HC|exact BF|apply zero|].
   eapply transitive;[apply forget_successor,second_bound|exact BF].
Defined.
Definition tail_point G C H V T M A R d L n k E F a v b i t u
 (MA:derives G (ArithmeticHereditaryFacts.model M R d A (Succ M)))
 (HC:derives G (Le (head_limit L) M))
 (BE:derives G (Le (binary GExtend E a) L))
 (BF:derives G (Le (binary GExtend F v) L)) (BK:derives G (Le (Succ k) L))
 (HE:derives G (environment C H V T M A n (Succ k) (binary GExtend E a) (binary GExtend F v) b))
 (HI:derives G (Le (Succ i) k))
 (HT:derives G (lookup M A E i t)) (HU:derives G (lookup M A F i u)) :
 derives G (certificate C H V T n t u b).
Proof.
 eapply use_environment;[exact HE|apply successor_monotone;exact HI| |].
 - eapply ArithmeticHereditaryConstructors.get_successor;[exact MA|exact HT|].
   apply (lookup_head G M L);[exact HC|exact BE| |].
   + eapply transitive;[exact HI|apply forget_successor;exact BK].
   + eapply transitive;[apply forget_successor;exact (ArithmeticEnvironmentLookupReconstruction.value_bound G M R d A E i t MA HT)|].
     eapply transitive;[apply forget_successor,first_bound|exact BE].
 - eapply ArithmeticHereditaryConstructors.get_successor;[exact MA|exact HU|].
   apply (lookup_head G M L);[exact HC|exact BF| |].
   + eapply transitive;[exact HI|apply forget_successor;exact BK].
   + eapply transitive;[apply forget_successor;exact (ArithmeticEnvironmentLookupReconstruction.value_bound G M R d A F i u MA HU)|].
     eapply transitive;[apply forget_successor,first_bound|exact BF].
Defined.
Definition tail G C H V T M A R d L n k E F a v b
 (MA:derives G (ArithmeticHereditaryFacts.model M R d A (Succ M)))
 (HC:derives G (Le (head_limit L) M))
 (BE:derives G (Le (binary GExtend E a) L))
 (BF:derives G (Le (binary GExtend F v) L)) (BK:derives G (Le (Succ k) L))
 (HE:derives G (environment C H V T M A n (Succ k) (binary GExtend E a) (binary GExtend F v) b)) :
 derives G (environment C H V T M A n k E F b).
Proof.
 pose proof (push 3 M G _ MA) as PA;unfold ArithmeticQuantifierBlocks.raise in PA;rewrite ArithmeticHereditaryFacts.model_rename in PA.
 pose proof (push 3 M G _ HC) as PC;unfold ArithmeticQuantifierBlocks.raise in PC;cbn [rename_formula] in PC;rewrite head_limit_rename in PC.
 pose proof (push 3 M G _ BE) as PE;unfold ArithmeticQuantifierBlocks.raise in PE;cbn [rename_formula] in PE;rewrite binary_rename in PE.
 pose proof (push 3 M G _ BF) as PF;unfold ArithmeticQuantifierBlocks.raise in PF;cbn [rename_formula] in PF;rewrite binary_rename in PF.
 pose proof (push 3 M G _ BK) as PK;unfold ArithmeticQuantifierBlocks.raise in PK;cbn [rename_formula rename_term] in PK.
 pose proof (push 3 M G _ HE) as PH;unfold ArithmeticQuantifierBlocks.raise in PH;rewrite environment_rename,!binary_rename in PH.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 eapply tail_point;[relax PA|relax PC|relax PE|relax PF|relax PK|relax PH|apply under,under,here|apply under,here|apply here].
Defined.
End ArithmeticReadbackSupportProjection.
Print Assumptions ArithmeticReadbackSupportProjection.head.
Print Assumptions ArithmeticReadbackSupportProjection.tail.
