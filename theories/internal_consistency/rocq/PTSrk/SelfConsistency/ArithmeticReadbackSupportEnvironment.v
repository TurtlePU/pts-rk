(** Empty and extension rules for the bounded pointwise environment
    invariant. Every accepted lookup is handled by the original two clauses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
Module ArithmeticReadbackSupportEnvironment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.

Definition empty_left G C H V T M A R d n k F b
 (MA:derives G (ArithmeticHereditaryFacts.model M R d A (Succ M))) :
 derives G (environment C H V T M A n k (atom GEmpty) F b).
Proof.
 pose proof (push 3 M G _ MA) as PA;unfold ArithmeticQuantifierBlocks.raise in PA;rewrite ArithmeticHereditaryFacts.model_rename in PA.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 apply false_elim;eapply ArithmeticEnvironmentScopeCases.empty_get;[relax PA|apply under,here].
Defined.
Definition empty_right G C H V T M A R d n k E b
 (MA:derives G (ArithmeticHereditaryFacts.model M R d A (Succ M))) :
 derives G (environment C H V T M A n k E (atom GEmpty) b).
Proof.
 pose proof (push 3 M G _ MA) as PA;unfold ArithmeticQuantifierBlocks.raise in PA;rewrite ArithmeticHereditaryFacts.model_rename in PA.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 apply false_elim;eapply ArithmeticEnvironmentScopeCases.empty_get;[relax PA|apply here].
Defined.

Definition get_clause (step:bool):=if step then ArithmeticHereditaryProgram.get_successor else ArithmeticHereditaryProgram.get_zero.
Definition get_index (step:bool):=if step then Succ (Var 2) else Zero.
Definition get_value (step:bool):=if step then Var 3 else Var 1.
Lemma get_head step : ArithmeticHornProofs.ArithmeticHornProofs.head (body (get_clause step))=
 ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet
 [binary GExtend (Var 0) (Var 1);get_index step;get_value step].
Proof. destruct step;reflexivity. Qed.

Definition extension_case G step C H V T M A R d n k E F b a v i t u
 (MA:derives G (ArithmeticHereditaryFacts.model M R d A (Succ M)))
 (HE:derives G (environment C H V T M A n k E F b))
 (HV:derives G (certificate C H V T n a v b))
 (HI:derives G (Le (Succ i) (Succ k)))
 (HU:derives G (lookup M A (binary GExtend F v) i u)) :
 branch (get_clause step) G M R d A (Succ M)
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [binary GExtend E a;i;t])
 (certificate C H V T n t u b).
Proof.
 unfold branch;set (m:=local_count (body (get_clause step))) in *.
 pose proof (push m M G _ MA) as PA;unfold ArithmeticQuantifierBlocks.raise in PA;rewrite ArithmeticHereditaryFacts.model_rename in PA.
 pose proof (push m M G _ HE) as PE;unfold ArithmeticQuantifierBlocks.raise in PE;rewrite environment_rename in PE.
 pose proof (push m M G _ HV) as PV;unfold ArithmeticQuantifierBlocks.raise in PV;rewrite certificate_rename in PV.
 pose proof (push m M G _ HI) as PI;unfold ArithmeticQuantifierBlocks.raise in PI;cbn [rename_formula rename_term] in PI.
 pose proof (push m M G _ HU) as PU;unfold ArithmeticQuantifierBlocks.raise in PU;rewrite lookup_rename,binary_rename in PU.
 unfold ArithmeticQuantifierBlocks.raise;rewrite certificate_rename.
 match goal with |-derives ?Ctx _=>
 pose proof (argument Ctx (get_clause step) R d A (Succ M) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet)
 [binary GExtend (Var 0) (Var 1);get_index step;get_value step] [binary GExtend E a;i;t] 0 (get_head step) (here _ _)) as EE;
 pose proof (argument Ctx (get_clause step) R d A (Succ M) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet)
 [binary GExtend (Var 0) (Var 1);get_index step;get_value step] [binary GExtend E a;i;t] 1 (get_head step) (here _ _)) as EI;
 pose proof (argument Ctx (get_clause step) R d A (Succ M) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet)
 [binary GExtend (Var 0) (Var 1);get_index step;get_value step] [binary GExtend E a;i;t] 2 (get_head step) (here _ _)) as ET;
 assert (GT:derives Ctx (lookup (up m M) (up m A) (binary GExtend (up m F) (up m v)) (get_index step) (up m u)))
 by (eapply transport;[|apply under;exact PU];split;[apply eq_reflexivity|split;[apply symmetry;exact EI|split;[apply eq_reflexivity|exact tt]]])
 end.
 cbn [nth] in EE,EI,ET;unfold up in EE;rewrite binary_rename in EE.
 destruct step.
 - cbn [get_clause get_index get_value] in *;unfold m in *;cbn [local_count] in *.
   match goal with |-derives ?Ctx _=>
   pose proof (recursive_premise Ctx ArithmeticHereditaryProgram.get_successor R d A (Succ M)
    (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvGet [binary GExtend E a;i;t])
    0 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as GC
   end.
   eapply use_environment;[apply under;exact PE| | |].
   + apply reflects;eapply left_equality;[apply symmetry,successor;exact EI|apply under;exact PI].
   + eapply transport;[|exact GC];split;[eapply binary_first;exact EE|split;[apply eq_reflexivity|split;[exact ET|exact tt]]].
   + eapply ArithmeticEnvironmentLookupViews.successor_view;[apply under;exact PA|exact GT].
 - cbn [get_clause get_index get_value] in *;unfold m in *;cbn [local_count] in *.
   eapply certificate_t_equal;[|eapply certificate_v_equal;[|apply under;exact PV]].
   + eapply ArithmeticEquality.transitivity;[apply symmetry;eapply binary_second;exact EE|exact ET].
   + apply symmetry;eapply ArithmeticEnvironmentLookupViews.zero_value;[apply under;exact PA|exact GT].
Defined.

Definition extension_point G C H V T M A R d n k E F b a v i t u
 (MA:derives G (ArithmeticHereditaryFacts.model M R d A (Succ M)))
 (HE:derives G (environment C H V T M A n k E F b))
 (HV:derives G (certificate C H V T n a v b))
 (HI:derives G (Le (Succ i) (Succ k)))
 (HT:derives G (lookup M A (binary GExtend E a) i t))
 (HU:derives G (lookup M A (binary GExtend F v) i u)) :
 derives G (certificate C H V T n t u b).
Proof.
 eapply ArithmeticHereditaryFacts.cases;[|exact MA|exact HT].
 split;[exact (extension_case G false C H V T M A R d n k E F b a v i t u MA HE HV HI HU)|].
 split;[exact (extension_case G true C H V T M A R d n k E F b a v i t u MA HE HV HI HU)|exact tt].
Defined.
Definition extension G C H V T M A R d n k E F b a v
 (MA:derives G (ArithmeticHereditaryFacts.model M R d A (Succ M)))
 (HE:derives G (environment C H V T M A n k E F b))
 (HV:derives G (certificate C H V T n a v b)) :
 derives G (environment C H V T M A n (Succ k) (binary GExtend E a) (binary GExtend F v) b).
Proof.
 pose proof (push 3 M G _ MA) as PA;unfold ArithmeticQuantifierBlocks.raise in PA;rewrite ArithmeticHereditaryFacts.model_rename in PA.
 pose proof (push 3 M G _ HE) as PE;unfold ArithmeticQuantifierBlocks.raise in PE;rewrite environment_rename in PE.
 pose proof (push 3 M G _ HV) as PV;unfold ArithmeticQuantifierBlocks.raise in PV;rewrite certificate_rename in PV.
 unfold environment,up;rewrite !binary_rename.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 eapply extension_point;[relax PA|relax PE|relax PV|apply under,under,here|apply under,here|apply here].
Defined.
End ArithmeticReadbackSupportEnvironment.
Print Assumptions ArithmeticReadbackSupportEnvironment.extension.
