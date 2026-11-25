(** A single joined output pair with terminal insertion charged after
    every retained prefix. Both projections keep the actual witnesses. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticBoundedBlockMapping
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedResult ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths
 ArithmeticFusedGradedPaths ArithmeticFusedPathClosure ArithmeticTypedReplacementSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticCheckerFacts ArithmeticFusedFutureTyping ArithmeticTypingOffsetOrigin
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticFusedGradedResult ArithmeticFusedResidualObservation.
Module ArithmeticFusedResidualResult.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module P:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module Full:=ArithmeticFusedGradedResult.ArithmeticFusedGradedResult.
Module C:=ArithmeticFusedPathClosure.ArithmeticFusedPathClosure.
Module R:=ArithmeticFusedFutureGuardedResult.ArithmeticFusedFutureGuardedResult.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation root := Full.root.
Definition point L Q seed g t A u V:=And (ArithmeticFusedFutureComputedEntry.joined L t A u V)
 (And (Le (root L u V) (ArithmeticFusedInsertionPaths.limit Q)) (P.validity Q seed g (root L u V))).
Definition result L Q bound seed g t A:=exists_block 2 bound
 (point (lift 2 L) (W.up0 2 Q) (up 2 seed) (up 2 g) (up 2 t) (up 2 A) (Var 1) (Var 0)).
Lemma point_bounded L Q seed g t A u V:bounded (point L Q seed g t A u V).
Proof.
 unfold point;apply bounded_and.
 - unfold ArithmeticFusedFutureComputedEntry.joined,ArithmeticFusedFutureComputedEntry.anchored.
   repeat first [apply ArithmeticTypedReplacementSyntax.point_bounded|apply ArithmeticTypedEnvironmentSyntax.replaced_bounded|
     apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticFusedFutureTyping.all_bounded|apply bounded_and].
 - apply bounded_and;[constructor|apply P.validity_bounded].
Qed.
Lemma result_bounded L Q bound seed g t A:bounded (result L Q bound seed g t A).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_ren L Q seed g t A u V f:rename_formula f (point L Q seed g t A u V)=
 point (ren f L) (W.ren f Q) (rn f seed) (rn f g) (rn f t) (rn f A) (rn f u) (rn f V).
Proof.
 unfold point,Full.root;cbn [rename_formula];rewrite ArithmeticFusedFutureComputedEntry.joined_ren,
 P.validity_ren,ArithmeticFusedScopedPaths.limit_ren,!ArithmeticFusedScopedPaths.node_ren;reflexivity.
Qed.
Lemma result_ren L Q bound seed g t A f:rename_formula f (result L Q bound seed g t A)=
 result (ren f L) (W.ren f Q) (rn f bound) (rn f seed) (rn f g) (rn f t) (rn f A).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,lift_ren,W.ren_up,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma point_sub L Q seed g t A u V f:subst_formula f (point L Q seed g t A u V)=
 point (sub f L) (W.sub f Q) (sb f seed) (sb f g) (sb f t) (sb f A) (sb f u) (sb f V).
Proof.
 unfold point,Full.root,ArithmeticFusedFutureComputedEntry.joined,ArithmeticFusedFutureComputedEntry.anchored,
   ArithmeticTypingOffsetOrigin.type_scope;cbn [subst_formula].
 rewrite ArithmeticTypedReplacementSyntax.point_subst,!ArithmeticTypedEnvironmentSyntax.replaced_subst,
   !ArithmeticCheckerFacts.fact_subst,ArithmeticFusedFutureTyping.all_sub,P.validity_sub,
   ArithmeticFusedScopedPaths.limit_sub,!ArithmeticFusedScopedPaths.node_sub;reflexivity.
Qed.
Lemma result_sub L Q bound seed g t A f:subst_formula f (result L Q bound seed g t A)=
 result (sub f L) (W.sub f Q) (sb f bound) (sb f seed) (sb f g) (sb f t) (sb f A).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,lift_sub,W.sub_up,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.

Definition introduce G L Q bound seed g t A u V (bu:derives G (Le u bound)) (bv:derives G (Le V bound))
 (h:derives G (point L Q seed g t A u V)):derives G (result L Q bound seed g t A).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>V|_=>u end)).
 - intros [|[|i]] hi;try lia;assumption.
 - rewrite point_sub,assign_params,W.sub_assign,!ArithmeticLocalAssignments.assign_up;exact h.
Defined.

Definition project_point G L Q seed g t A u V (h:derives G (point L Q seed g t A u V)) :
 derives G (R.point L Q t A u V).
Proof.
 apply and_intro;[exact (and_left _ _ _ h)|].
 apply P.at_zero;eapply (P.observe _ Q seed g (root L u V) Zero (depth L) (context L) u V).
 - exact (and_right _ _ _ (and_right _ _ _ h)).
 - apply C.identity;exact (and_left _ _ _ (and_right _ _ _ h)).
Defined.
Definition project G L Q bound seed g t A (h:derives G (result L Q bound seed g t A)):
 derives G (R.result L Q bound t A).
Proof.
 unfold result,R.result in *.
 eapply (ArithmeticBoundedBlockMapping.map_block 2 bound);[|exact h].
 apply project_point with (seed:=up 2 seed) (g:=up 2 g);apply here.
Defined.
Definition restrict_point G L Q seed g t A u V (h:derives G (Full.point L Q seed g t A u V)):
 derives G (point L Q seed g t A u V).
Proof.
 apply and_intro;[exact (and_left _ _ _ h)|].
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ h))|].
 apply P.restrict;exact (and_right _ _ _ (and_right _ _ _ h)).
Defined.
Definition restrict G L Q bound seed g t A (h:derives G (Full.result L Q bound seed g t A)):
 derives G (result L Q bound seed g t A).
Proof.
 unfold result,Full.result in *;eapply (ArithmeticBoundedBlockMapping.map_block 2 bound);[|exact h].
 apply restrict_point,here.
Defined.
End ArithmeticFusedResidualResult.
Print Assumptions ArithmeticFusedResidualResult.introduce.
Print Assumptions ArithmeticFusedResidualResult.project.
Print Assumptions ArithmeticFusedResidualResult.restrict.
