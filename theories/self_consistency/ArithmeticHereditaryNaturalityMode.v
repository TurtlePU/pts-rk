(** The two replacement branches share their binder and application proofs.
    The native Boolean selects the two already stated bounded EA properties. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryFunctionSetup ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticInterchangeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNaturalityUse ArithmeticEnvironmentMapLift ArithmeticEnvironmentAlignmentLift.
Module ArithmeticHereditaryNaturalityMode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax.
Definition environment (aligned_mode:bool) P k E F:=if aligned_mode then aligned P (Succ k) k E F else mapped P k E F.
Definition input (aligned_mode:bool) P k t s:=if aligned_mode then shifted P (Succ k) t s else Eq t s.
Definition lifted E:=binary GExtend E (unary TVar Zero).
Lemma lifted_rename E f : rename_term f (lifted E)=lifted (rename_term f E).
Proof. unfold lifted;rewrite binary_rename,unary_rename;reflexivity. Qed.
Lemma environment_rename mode P k E F f : rename_formula f (environment mode P k E F)=
 environment mode (rename_parameters f P) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. destruct mode;unfold environment;[rewrite aligned_rename|rewrite mapped_rename];reflexivity. Qed.
Lemma environment_subst mode P k E F s0 : subst_formula s0 (environment mode P k E F)=
 environment mode (subst_parameters s0 P) (subst_term s0 k) (subst_term s0 E) (subst_term s0 F).
Proof. destruct mode;unfold environment;[rewrite aligned_subst|rewrite mapped_subst];reflexivity. Qed.
Lemma input_rename mode P k t s f : rename_formula f (input mode P k t s)=
 input mode (rename_parameters f P) (rename_term f k) (rename_term f t) (rename_term f s).
Proof. destruct mode;unfold input;[rewrite shifted_rename|];reflexivity. Qed.
Lemma input_subst mode P k t s s0 : subst_formula s0 (input mode P k t s)=
 input mode (subst_parameters s0 P) (subst_term s0 k) (subst_term s0 t) (subst_term s0 s).
Proof. destruct mode;unfold input;[rewrite shifted_subst|];reflexivity. Qed.
Definition replacement_use G mode P r n E t v k F s w
 (HI:derives G (replace_result P r n E t v)) (BV:derives G (Le v (worker_bound P)))
 (HK:derives G (Le k n)) (HE:derives G (environment mode P k E F)) (HS:derives G (input mode P k t s))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;s;w])) : derives G (shifted P k v w).
Proof.
 destruct mode.
 - exact (ArithmeticHereditaryNaturalityUse.aligned_use G P r n E t v k F s w HI BV HK HE HS HF).
 - eapply ArithmeticHereditaryNaturalityUse.mapped_use;[exact HI|exact BV|exact HK|exact HE|].
   eapply transport;[|exact HF];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HS|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
Definition environment_lift G mode P k E F X Y (HM:derives G (conditions P))
 (BK:derives G (Le (Succ (Succ k)) (worker_bound P)))
 (BX:derives G (Le (lifted X) (worker_bound P))) (BY:derives G (Le (lifted Y) (worker_bound P)))
 (HE:derives G (environment mode P k E F))
 (HX:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [E;X]))
 (HY:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvShift) [F;Y])) :
 derives G (environment mode P (Succ k) (lifted X) (lifted Y)).
Proof.
 destruct mode.
 - eapply (ArithmeticEnvironmentAlignmentLift.lift G (base P));[exact (alignment_conditions G P HM)|exact BK|apply forget_successor;exact BK|exact (zero_guard G P HM)|exact BX|exact BY|exact HE|exact HX|exact HY].
 - eapply (ArithmeticEnvironmentMapLift.lift G (base P));[exact (map_conditions G P HM)|apply forget_successor;exact BK|exact (zero_guard G P HM)|exact BX|exact BY|exact HE|exact HX|exact HY].
Defined.
End ArithmeticHereditaryNaturalityMode.
Print Assumptions ArithmeticHereditaryNaturalityMode.replacement_use.
Print Assumptions ArithmeticHereditaryNaturalityMode.environment_lift.
