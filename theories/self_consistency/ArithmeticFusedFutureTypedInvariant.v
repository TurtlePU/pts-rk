(** The recursive result for one source typing, at one supported frame.
    It covers that frame and its actual typed prefixes, while keeping the
    classifier fixed. It does not quantify over arbitrary environments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder
 ArithmeticTypingOffsetParameters ArithmeticTypedOffsetPrefix ArithmeticFusedEnvironmentWidth ArithmeticFixedOriginInterpretation ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetEnvironmentBridge
 ArithmeticFusedWorkerRow ArithmeticFusedFutureSibling ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureSupportedPrior
 ArithmeticFusedTypingInvariant ArithmeticFusedTypedChild ArithmeticFusedFutureLeaves ArithmeticFusedWorkerLeaves ArithmeticArgumentPruning ArithmeticTypingLeafSteps ArithmeticCheckerProgram.
Module ArithmeticFusedFutureTypedInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation rn:=rename_term.
Local Abbreviation box:=ArithmeticFusedFutureSupportedPrior.box.
Local Abbreviation base:=ArithmeticFusedFutureSupportedPrior.base.
Local Abbreviation next:=ArithmeticFusedFutureSupportedPrior.in_world.
Local Abbreviation world P d X:=(ArithmeticFusedFutureSibling.world (prefixes P) (depth P) (context P) d X).
Local Abbreviation obs P d F:=(ArithmeticOffsetEnvironmentBridge.output (maps P) d (depth P) (arity P) (env P) F).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition leaves P I B t A:=alls 1 I (base (lift 1 P)(up 1 I)(up 1 B)(up 1 t)(up 1 A)(Var 0)).
Definition shifts P I B t A:=alls 3 (box P I) (next (lift 3 P)(up 3 I)(up 3 B)(up 3 t)(up 3 A)(Var 2)(Var 1)(Var 0)).
Definition spec P I B t A:=And (leaves P I B t A)(shifts P I B t A).
Lemma leaves_ren P I B t A f:rename_formula f (leaves P I B t A)=leaves (ren f P)(rn f I)(rn f B)(rn f t)(rn f A).
Proof. unfold leaves;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,ArithmeticFusedFutureSupportedPrior.base_ren,lift_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma shifts_ren P I B t A f:rename_formula f (shifts P I B t A)=shifts (ren f P)(rn f I)(rn f B)(rn f t)(rn f A).
Proof. unfold shifts;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,ArithmeticFusedFutureSupportedPrior.world_ren,lift_ren,!ArithmeticBoundedClauseSyntax.up_rename,ArithmeticFusedFutureSupportedPrior.box_ren;reflexivity. Qed.
Lemma spec_ren P I B t A f:rename_formula f (spec P I B t A)=spec (ren f P)(rn f I)(rn f B)(rn f t)(rn f A).
Proof. unfold spec;cbn [rename_formula];rewrite leaves_ren,shifts_ren;reflexivity. Qed.
Lemma box_sub P I f:subst_term f (box P I)=box (sub f P)(subst_term f I).
Proof. reflexivity. Qed.
Lemma leaves_sub P I B t A f:subst_formula f (leaves P I B t A)=leaves (sub f P)(subst_term f I)(subst_term f B)(subst_term f t)(subst_term f A).
Proof. unfold leaves;rewrite ArithmeticUniversalBlocks.block_subst,ArithmeticFusedFutureSupportedPrior.base_sub,lift_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma shifts_sub P I B t A f:subst_formula f (shifts P I B t A)=shifts (sub f P)(subst_term f I)(subst_term f B)(subst_term f t)(subst_term f A).
Proof. unfold shifts;rewrite ArithmeticUniversalBlocks.block_subst,ArithmeticFusedFutureSupportedPrior.world_sub,lift_sub,!ArithmeticGroundHornSyntax.lifted_up,box_sub;reflexivity. Qed.
Lemma spec_sub P I B t A f:subst_formula f (spec P I B t A)=spec (sub f P)(subst_term f I)(subst_term f B)(subst_term f t)(subst_term f A).
Proof. unfold spec;cbn [subst_formula];rewrite leaves_sub,shifts_sub;reflexivity. Qed.
Lemma spec_bounded P I B t A:bounded (spec P I B t A).
Proof.
 apply bounded_and;[apply alls_bounded,ArithmeticFusedWorkerRow.point_bounded|].
 apply alls_bounded,bounded_imp;[|apply bounded_imp;[apply ArithmeticOffsetEnvironmentBridge.output_bounded|apply ArithmeticFusedWorkerRow.point_bounded]].
 unfold world,ArithmeticFusedFutureSibling.world;apply bounded_and;[constructor|apply bounded_and;[constructor|apply ArithmeticTypedOffsetPrefix.state_bounded]].
Qed.
Definition at_base G P I B t A L (H:derives G (spec P I B t A)) (L0:derives G (Le L I)):
 derives G (base P I B t A L).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 1 G I _ (fun _=>L) ltac:(intros;exact L0) (and_left _ _ _ H)) as Q.
 rewrite ArithmeticFusedFutureSupportedPrior.base_sub,assign_params,!ArithmeticLocalAssignments.assign_up in Q;exact Q.
Qed.
Definition at_world G P I B t A d X F (H:derives G (spec P I B t A)) (W:derives G (world P d X)) (Y:derives G (obs P d F)):
 derives G (ArithmeticFusedWorkerRow.point (source P)(target P) I B (Succ Zero)(arity P)(domain P)(Add(depth P) d) X F t A
 (ArithmeticFusedEnvironmentWidth.limit (ceiling P))).
Proof.
 pose (a:=fun i:nat=>match i with 0=>F|1=>X|_=>d end).
 assert (BB:forall i,i<3->derives G (Le (a i)(box P I))).
 { intros [|[|[|i]]] Hi;cbn [a];try lia;unfold box.
   - eapply transitive;[exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ _ d (env P) F 2 ltac:(field Y))|do 3 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|]);apply ArithmeticDigitBounds.extend_left].
   - eapply transitive with (t:=ArithmeticFixedOriginInterpretation.seed (prefixes P));[field W|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|do 2 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|]);apply ArithmeticDigitBounds.extend_left]].
   - eapply transitive with (t:=ArithmeticTypingOffsetParameters.amount (prefixes P));[field W|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left]]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 G _ _ a BB (and_right _ _ _ H)) as Q.
 rewrite ArithmeticFusedFutureSupportedPrior.world_sub,assign_params,!ArithmeticLocalAssignments.assign_up in Q.
 exact (imp_elim _ _ _ (imp_elim _ _ _ Q W) Y).
Qed.
Theorem from_generic G P I B t A
 (H:derives G (ArithmeticFusedTypingInvariant.spec (source P)(target P) I B (Succ Zero)(arity P)(domain P) t A)):
 derives G (spec P I B t A).
Proof.
 apply and_intro.
 - pose proof (push 1 I G _ H) as P0;unfold raise in P0;rewrite ArithmeticFusedTypingInvariant.spec_rename in P0.
   apply introduce;apply ArithmeticFusedTypedChild.at_point;exact P0.
 - pose proof (push 3 (box P I) G _ H) as P0;unfold raise in P0;rewrite ArithmeticFusedTypingInvariant.spec_rename in P0.
   apply introduce;unfold ArithmeticFusedFutureSupportedPrior.in_world;do 2 apply imp_intro.
   apply ArithmeticFusedTypedChild.at_point;do 2 apply under;exact P0.
Qed.
Theorem leaf G (v:bool) P I B a A
 (M:derives G (ArithmeticFusedWorkerLeaves.setup (source P)(target P) I B)):
 derives G (spec P I B (ArithmeticCheckerProgram.unary (ArithmeticTypingLeafSteps.tag v) a) A).
Proof.
 apply and_intro.
 - pose proof (push 1 I G _ M) as PM;unfold raise in PM;rewrite ArithmeticFusedTypingInvariant.setup_rename in PM.
   apply introduce;unfold leaves,base,up;rewrite ArithmeticArgumentPruning.unary_rename.
   apply ArithmeticFusedFutureLeaves.point;exact PM.
 - pose proof (push 3 (box P I) G _ M) as PM;unfold raise in PM;rewrite ArithmeticFusedTypingInvariant.setup_rename in PM.
   apply introduce;unfold next;do 2 apply imp_intro;unfold up;rewrite ArithmeticArgumentPruning.unary_rename.
   apply ArithmeticFusedFutureLeaves.point;do 2 apply under;exact PM.
Qed.
End ArithmeticFusedFutureTypedInvariant.
Print Assumptions ArithmeticFusedFutureTypedInvariant.spec_bounded.
Print Assumptions ArithmeticFusedFutureTypedInvariant.at_base.
Print Assumptions ArithmeticFusedFutureTypedInvariant.at_world.
Print Assumptions ArithmeticFusedFutureTypedInvariant.from_generic.
Print Assumptions ArithmeticFusedFutureTypedInvariant.leaf.
