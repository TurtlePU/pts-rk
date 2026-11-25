(** One bounded pair of computed outputs, with ordinary and retained-world
    typing attached to those same witnesses. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticTypedReplacementSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetOrigin
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureTyping
 ArithmeticFusedFutureGuardedWorld ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticCheckerFacts.
Module ArithmeticFusedFutureGuardedResult.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Abbreviation guard:=ArithmeticFusedFutureGuardedWorld.all.
Local Abbreviation gup:=ArithmeticFusedFutureGuardedWorld.up0.
Definition point P Q t A u V:=And (ArithmeticFusedFutureComputedEntry.joined P t A u V)
 (guard Q (depth P) (context P) u V).
Definition result P Q B t A:=exists_block 2 B
 (point (lift 2 P) (gup 2 Q) (up 2 t) (up 2 A) (Var 1) (Var 0)).
Lemma point_bounded P Q t A u V:bounded (point P Q t A u V).
Proof.
 unfold point,ArithmeticFusedFutureComputedEntry.joined,ArithmeticFusedFutureComputedEntry.anchored.
 repeat first [apply ArithmeticTypedReplacementSyntax.point_bounded|apply ArithmeticTypedEnvironmentSyntax.replaced_bounded|
 apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticFusedFutureTyping.all_bounded|
 apply ArithmeticFusedFutureGuardedWorld.all_bounded|apply bounded_and].
Qed.
Lemma result_bounded P Q B t A:bounded (result P Q B t A).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_ren P Q t A u V f:rename_formula f (point P Q t A u V)=
 point (ren f P) (ArithmeticFusedFutureGuardedWorld.ren f Q) (rn f t) (rn f A) (rn f u) (rn f V).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFusedFutureComputedEntry.joined_ren,ArithmeticFusedFutureGuardedWorld.all_ren;reflexivity. Qed.
Lemma point_sub P Q t A u V f:subst_formula f (point P Q t A u V)=
 point (sub f P) (ArithmeticFusedFutureGuardedWorld.sub f Q) (sb f t) (sb f A) (sb f u) (sb f V).
Proof.
 unfold point,ArithmeticFusedFutureComputedEntry.joined,ArithmeticFusedFutureComputedEntry.anchored,ArithmeticTypingOffsetOrigin.type_scope;cbn [subst_formula].
 rewrite ArithmeticTypedReplacementSyntax.point_subst,!ArithmeticTypedEnvironmentSyntax.replaced_subst,
 !ArithmeticCheckerFacts.fact_subst,ArithmeticFusedFutureTyping.all_sub,ArithmeticFusedFutureGuardedWorld.all_sub;reflexivity.
Qed.
Lemma result_ren P Q B t A f:rename_formula f (result P Q B t A)=
 result (ren f P) (ArithmeticFusedFutureGuardedWorld.ren f Q) (rn f B) (rn f t) (rn f A).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,lift_ren,
 ArithmeticFusedFutureGuardedWorld.ren_up,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma result_sub P Q B t A f:subst_formula f (result P Q B t A)=
 result (sub f P) (ArithmeticFusedFutureGuardedWorld.sub f Q) (sb f B) (sb f t) (sb f A).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,lift_sub,
 ArithmeticFusedFutureGuardedWorld.sub_up,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition introduce G P Q B t A u V (bu:derives G (Le u B)) (bv:derives G (Le V B))
 (h:derives G (point P Q t A u V)):derives G (result P Q B t A).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>V|_=>u end)).
 - intros [|[|i]] hi;try lia;assumption.
 - rewrite point_sub,assign_params,ArithmeticFusedFutureGuardedWorld.sub_assign,!ArithmeticLocalAssignments.assign_up;
   exact h.
Defined.
End ArithmeticFusedFutureGuardedResult.
Print Assumptions ArithmeticFusedFutureGuardedResult.result_bounded.
Print Assumptions ArithmeticFusedFutureGuardedResult.result_sub.
