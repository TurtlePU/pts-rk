(** Keep the computed head and its graded captured environment in one strict result. *)
From Stdlib Require Import Lia Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticTypedEnvironmentSyntax ArithmeticFusedMemoryResult ArithmeticFusedCapturedSlotOriginReturn ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticBoundedBlockMapping
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedCapturedMemory
 ArithmeticFusedResidualResult ArithmeticWitnessAssignments ArithmeticLocalAssignments.

Module ArithmeticFusedIndexedMemoryResult.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module E:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module R:=ArithmeticFusedMemoryResult.ArithmeticFusedMemoryResult.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.

Definition selective O P tick L Q seed g t u V:=
 Imp (Not (ArithmeticTypedEnvironmentSyntax.lambda t)) (Imp (ArithmeticTypedEnvironmentSyntax.lambda u)
 (ArithmeticFusedCapturedSlotOriginReturn.origin O (ArithmeticWorkerConstructionSetup.source (E.construction L))
 (E.target L) P (E.prefixes L) Q (E.ceiling L) tick seed g (E.depth L) (E.context L) u V)).
Definition point O P tick L Q seed g t A u V:=
 And (R.point O P tick L Q seed g t A u V) (selective O P tick L Q seed g t u V).
Definition body O P tick L Q seed g t A:=point
 (ArithmeticHereditaryNormalSetup.up_parameters 2 O) (ArithmeticTypingOffsetParameters.up_parameters 2 P)
 (up 2 tick) (E.lift 2 L) (W.up0 2 Q) (up 2 seed) (up 2 g) (up 2 t) (up 2 A) (Var 1) (Var 0).
Definition result O P tick L Q bound seed g t A:=exists_block 2 bound (body O P tick L Q seed g t A).

Lemma point_bounded O P tick L Q seed g t A u V:bounded (point O P tick L Q seed g t A u V).
Proof. apply bounded_and;[apply R.point_bounded|unfold selective,Not;repeat first [apply bounded_imp|apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply ArithmeticFusedCapturedSlotOriginReturn.origin_bounded|constructor]]. Qed.
Lemma result_bounded O P tick L Q bound seed g t A:bounded (result O P tick L Q bound seed g t A).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_ren O P tick L Q seed g t A u V f:rename_formula f (point O P tick L Q seed g t A u V)=
 point (ArithmeticHereditaryNormalSetup.rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (rn f tick) (E.ren f L) (W.ren f Q) (rn f seed) (rn f g) (rn f t) (rn f A) (rn f u) (rn f V).
Proof. unfold point,selective,Not;cbn [rename_formula];rewrite R.point_ren,!ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticFusedCapturedSlotOriginReturn.origin_ren;reflexivity. Qed.
Lemma point_sub O P tick L Q seed g t A u V f:subst_formula f (point O P tick L Q seed g t A u V)=
 point (ArithmeticHereditaryNormalSetup.subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (sb f tick) (E.sub f L) (W.sub f Q) (sb f seed) (sb f g) (sb f t) (sb f A) (sb f u) (sb f V).
Proof. unfold point,selective,Not;cbn [subst_formula];rewrite R.point_sub,!ArithmeticTypedEnvironmentSyntax.lambda_subst,ArithmeticFusedCapturedSlotOriginReturn.origin_sub;reflexivity. Qed.
Lemma result_ren O P tick L Q bound seed g t A f:rename_formula f (result O P tick L Q bound seed g t A)=
 result (ArithmeticHereditaryNormalSetup.rename_parameters f O) (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (rn f tick) (E.ren f L) (W.ren f Q) (rn f bound) (rn f seed) (rn f g) (rn f t) (rn f A).
Proof. unfold result,body;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,
 ArithmeticHereditaryNormalSetup.up_parameters_rename,ArithmeticTypingOffsetParameters.up_parameters_rename,
 E.lift_ren,W.ren_up,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma result_sub O P tick L Q bound seed g t A f:subst_formula f (result O P tick L Q bound seed g t A)=
 result (ArithmeticHereditaryNormalSetup.subst_parameters f O) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (sb f tick) (E.sub f L) (W.sub f Q) (sb f bound) (sb f seed) (sb f g) (sb f t) (sb f A).
Proof. unfold result,body;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,
 ArithmeticHereditaryNormalSetup.up_parameters_subst,ArithmeticTypingOffsetParameters.up_parameters_subst,
 E.lift_sub,W.sub_up,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.

Definition introduce G O P tick L Q bound seed g t A u V (bu:derives G (Le u bound)) (bv:derives G (Le V bound))
 (h:derives G (point O P tick L Q seed g t A u V)):derives G (result O P tick L Q bound seed g t A).
Proof.
 unfold result,body;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>V|_=>u end)).
 - intros [|[|i]] hi;try lia;assumption.
 - rewrite point_sub,ArithmeticHereditaryNormalSetup.parameters_assign,ArithmeticTypingOffsetParameters.parameters_assign,
   E.assign_params,W.sub_assign,!ArithmeticLocalAssignments.assign_up;exact h.
Defined.
Definition eliminate G O P tick L Q bound seed g t A X
 (branch:derives (body O P tick L Q seed g t A::ArithmeticBoundedQuantifierBlocks.context 2 bound G)
   (ArithmeticQuantifierBlocks.raise 2 X))
 (h:derives G (result O P tick L Q bound seed g t A)):derives G X.
Proof. exact (ArithmeticBoundedQuantifierBlocks.eliminate 2 bound G _ X branch h). Defined.
Definition project G O P tick L Q bound seed g t A (h:derives G (result O P tick L Q bound seed g t A)):
 derives G (R.result O P tick L Q bound seed g t A).
Proof.
 unfold result,R.result in *;eapply (ArithmeticBoundedBlockMapping.map_block 2 bound);[|exact h].
 eapply and_left;apply here.
Defined.
End ArithmeticFusedIndexedMemoryResult.
Print Assumptions ArithmeticFusedIndexedMemoryResult.introduce.
Print Assumptions ArithmeticFusedIndexedMemoryResult.eliminate.
Print Assumptions ArithmeticFusedIndexedMemoryResult.project.
