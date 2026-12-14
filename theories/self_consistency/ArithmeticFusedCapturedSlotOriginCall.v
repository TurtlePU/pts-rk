(** Execute a graded captured origin without exposing its witnesses to the
    caller. A lambda returned by the call carries its extended graded slots. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedLiftFresh ArithmeticBinaryConstructors ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame ArithmeticFusedCapturedNumerics
 ArithmeticFusedCapturedSlots ArithmeticFusedCapturedSlotOrigin ArithmeticFusedCapturedSlotOriginCapture ArithmeticFusedCapturedSlotOriginReturn
 ArithmeticFusedCapturedOrigin ArithmeticFusedCapturedMemory ArithmeticFusedCapturedActivation ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedCapturedPrefix ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedResidualResult ArithmeticFusedMemoryCall ArithmeticFusedFutureVariableCapture
 ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice ArithmeticOffsetIdentityBudget ArithmeticFusedFutureSourceMemory
 ArithmeticFusedGradedLookup ArithmeticFusedFutureComputedEntry ArithmeticCheckerFacts.
Module ArithmeticFusedCapturedSlotOriginCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation dst:=ArithmeticFusedCapturedPrefix.target.
Local Abbreviation cap:=ArithmeticFusedCapturedNumerics.width.
Local Abbreviation W:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation wu:=ArithmeticFusedFutureGuardedWorld.up0.
Local Abbreviation wr:=ArithmeticFusedFutureGuardedWorld.ren.
Local Abbreviation so:=ArithmeticFusedCapturedSlotOriginReturn.origin.
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary TLam).
Local Abbreviation rn:=rename_term.
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation off:=ArithmeticTypingOffsetParameters.up_parameters.
Local Abbreviation R O s v seed g n D y V:=(so O (K0 s) (interpretation s) (source s) (dst s v)
 (W s v) (bound s) (tick v) seed g n D y V).
Local Abbreviation old:=ArithmeticFusedCapturedMemory.origin_point.
Local Abbreviation mem O s v fn X Y q k C E t T:=(ArithmeticFusedMemoryCall.C.origin_point O (K0 s)
 (source s) (dst s v) (bound s) (tick v) (depth v) (context v) fn (pi X Y) q k C E t T).
Local Abbreviation slot s v seed g E:=(ArithmeticFusedCapturedSlots.slots (K0 s) (interpretation s) (W s v)
 seed g (depth v) (context v) E).
Local Abbreviation argat s v seed g arg T u X:=(ArithmeticFusedResidualResult.point (local s v) (W s v) seed g arg T u X).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].

Definition returned O K J P Q W0 m tick seed g n D y V r:=
 And (typing J n D y V) (And (classified J r n D V)
 (Imp (lambda y) (so O K J P Q W0 m tick seed g n D y V))).
Definition result O s v seed g r:=exists_block 2 (cap O s)
 (returned (up_parameters 2 O) (up_parameters 2 (K0 s)) (up_parameters 2 (interpretation s)) (off 2 (source s))
 (off 2 (dst s v)) (wu 2 (W s v)) (up 2 (bound s)) (up 2 (tick v)) (up 2 seed) (up 2 g)
 (up 2 (depth v)) (up 2 (context v)) (Var 1) (Var 0) (up 2 r)).
Lemma result_ren O s v seed g r f:rename_formula f (result O s v seed g r)=
 result (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f seed) (rn f g) (rn f r).
Proof. unfold result,returned;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn [rename_formula];
 rewrite typing_rename,classified_rename,lambda_rename,ArithmeticFusedCapturedSlotOriginReturn.origin_ren,
 !up_parameters_rename,!ArithmeticTypingOffsetParameters.up_parameters_rename,ArithmeticFusedFutureGuardedWorld.ren_up,
 !ArithmeticBoundedClauseSyntax.up_rename,ArithmeticFusedCapturedNumerics.width_ren,source_ren,interp_ren,
 ArithmeticFusedCapturedPrefix.target_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren;reflexivity. Qed.
Lemma result_bounded O s v seed g r:bounded (result O s v seed g r).
Proof. apply exists_bounded,bounded_and;[apply typing_bounded|apply bounded_and;[apply classified_bounded|
 apply bounded_imp;[apply lambda_bounded|apply ArithmeticFusedCapturedSlotOriginReturn.origin_bounded]]]. Qed.
Definition observe G O s v seed g r q k C E t T b
 (answer:derives G (ArithmeticFusedCapturedSlotOriginReturn.answer O (K0 s) (interpretation s) (source s) (dst s v)
 (W s v) (bound s) q (tick v) seed g (cap O s) k C (depth v) (context v) E t T b r)):
 derives G (result O s v seed g r).
Proof.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact answer].
 match goal with |-derives (?p::?J) _=>pose proof (and_left _ _ _ (here J p)) as body end.
 apply and_intro;[field (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ body)))|].
 apply and_intro;[field (and_right _ _ _ (and_left _ _ _ body))|eapply and_right;apply here].
Defined.
Local Ltac moved_slots mv h name:=pose proof (mv _ h) as name;
 rewrite ArithmeticFusedCapturedSlots.slots_ren,interp_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren in name.
Local Ltac moved_arg mv h name:=pose proof (mv _ h) as name;
 rewrite ArithmeticFusedResidualResult.point_ren,local_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren in name.

Definition grades G O s v fn X Y u seed g arg T q k C E ann tm B r
 (data:ArithmeticFusedMemoryCall.inputs G O s v X Y u)
 (arg_point:derives G (argat s v seed g arg T u X)) (slots:derives G (slot s v seed g E))
 (original:derives G (mem O s v fn X Y q k C E (lam ann tm) B))
 (opened:derives G (ArithmeticWorkerBodyParallelResetGrade.exposed O k C ann tm B r)):derives G (result O s v seed g r).
Proof.
 eapply eliminate;[|exact opened];unfold raise;rewrite result_ren.
 pose (f:=fun i:nat=>5+i).
 match goal with |-derives (?p::_) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 5 (normal_bound O) G p) end.
 pose (data':=ArithmeticFusedMemoryCall.transfer _ _ f O s v X Y u mv data).
 pose proof (ArithmeticFusedMemoryCall.move_origin _ _ f _ _ _ _ _ _ _ _ _ _ _ _ mv original) as mm.
 rewrite ArithmeticBinaryConstructors.binary_rename in mm.
 moved_slots mv slots ss. moved_arg mv arg_point aa.
 eapply observe;eapply (ArithmeticFusedCapturedSlotOriginReturn.total _ (rename_parameters f O) (source (move_setup f s))
  (move_setup f s) (move_frame f v) (rn f fn) (rn f q) (rn f k) (rn f C) (rn f E) (rn f ann) (rn f tm) (rn f B)
  (rn f r) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) (rn f X) (rn f Y) (rn f u) (rn f seed) (rn f g) (rn f arg) (rn f T));
 [exact (ArithmeticFusedMemoryCall.activation data')|exact (ArithmeticFusedMemoryCall.size data')|
 apply and_intro;assumption|apply here|exact (ArithmeticFusedMemoryCall.initial data')|exact (ArithmeticFusedMemoryCall.reserve data')|
 exact (ArithmeticFusedMemoryCall.argument data')|exact (ArithmeticFusedMemoryCall.product_price data')|exact aa].
Defined.

Definition located G O s v fn X Y u seed g arg T q k C E t B r
 (data:ArithmeticFusedMemoryCall.inputs G O s v X Y u)
 (arg_point:derives G (argat s v seed g arg T u X)) (slots:derives G (slot s v seed g E))
 (original:derives G (mem O s v fn X Y q k C E t B))
 (opened:derives G (ArithmeticFusedCapturedOrigin.proper O k C t B r)):derives G (result O s v seed g r).
Proof.
 eapply eliminate;[|exact opened];unfold raise;rewrite result_ren.
 pose (f:=fun i:nat=>2+i).
 match goal with |-derives (?p::?J) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 t G p);pose proof (here J p) as both end.
 moved_slots mv slots ss. moved_arg mv arg_point aa.
 eapply (grades _ (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f fn) (rn f X) (rn f Y) (rn f u)
  (rn f seed) (rn f g) (rn f arg) (rn f T) (rn f q) (rn f k) (rn f C) (rn f E) (Var 1) (Var 0) (rn f B) (rn f r)).
 - exact (ArithmeticFusedMemoryCall.transfer _ _ f _ _ _ _ _ _ mv data).
 - exact aa.
 - exact ss.
 - eapply ArithmeticFusedMemoryCall.literal_origin;[exact (and_left _ _ _ both)|exact (ArithmeticFusedMemoryCall.move_origin _ _ f _ _ _ _ _ _ _ _ _ _ _ _ mv original)].
 - exact (and_right _ _ _ both).
Defined.

(** Transport only the selected field. The same frame parameters also
    occur in the assumptions that bind the six witnesses. *)
Local Definition raised_slots G s v seed g E f
 (h:derives G (ArithmeticFusedCapturedSlots.slots (rename_parameters f (K0 s))
 (rename_parameters f (interpretation s)) (wr f (W s v)) (rn f seed) (rn f g)
 (rn f (depth v)) (rn f (context v)) E)):
 derives G (slot (move_setup f s) (move_frame f v) (rn f seed) (rn f g) E).
Proof. rewrite (ArithmeticFusedFutureGuardedFrame.worlds_ren s v f),(interp_ren s f) in h;exact h. Defined.
Local Definition raised_origin G O s v fn X Y q k C E t T f
 (h:derives G (old (rename_parameters f O) (rename_parameters f (K0 s)) (pr f (source s)) (pr f (dst s v))
 (rn f (bound s)) (rn f (tick v)) (rn f (depth v)) (rn f (context v)) (rn f fn) (rn f (pi X Y)) q k C E t T)):
 derives G (mem (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f fn) (rn f X) (rn f Y) q k C E t T).
Proof. rewrite (source_ren s f),(ArithmeticFusedCapturedPrefix.target_ren s v f),ArithmeticBinaryConstructors.binary_rename in h;exact h. Defined.
Definition run G O s v fn X Y u seed g arg T r
 (data:ArithmeticFusedMemoryCall.inputs G O s v X Y u)
 (arg_point:derives G (argat s v seed g arg T u X))
 (cl:derives G (classified (interpretation s) r (depth v) (context v) (pi X Y)))
 (origin_at:derives G (R O s v seed g (depth v) (context v) fn (pi X Y))):
 derives G (result O s v seed g r).
Proof.
 eapply eliminate;[|exact origin_at];unfold raise;rewrite result_ren.
 pose (f:=fun i:nat=>6+i).
 match goal with |-derives (?p::?J) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 6 (ArithmeticFusedCapturedMemory.origin_box O (bound s)) G p);pose proof (here J p) as both end.
 pose (s':=move_setup f s);pose (v':=move_frame f v).
 pose (data':=ArithmeticFusedMemoryCall.transfer _ _ f O s v X Y u mv data).
 moved_arg mv arg_point aa.
 pose proof (mv _ cl) as cc;rewrite classified_rename,ArithmeticBinaryConstructors.binary_rename,interp_ren in cc.
 pose proof (raised_origin _ O s v fn X Y (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) f (and_left _ _ _ both)) as mm.
 pose proof (raised_slots _ s v seed g (Var 2) f (and_right _ _ _ both)) as ss.
 eapply (located _ (rename_parameters f O) s' v' (rn f fn) (rn f X) (rn f Y) (rn f u) (rn f seed) (rn f g)
   (rn f arg) (rn f T) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) (rn f r)).
 - exact data'.
 - exact aa.
 - exact ss.
 - exact mm.
 - eapply (ArithmeticFusedCapturedActivation.proper _ (rename_parameters f O) (source s') s' v' (rn f fn)
   (pi (rn f X) (rn f Y)) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) (rn f r) (rn f X) (rn f Y)
   (ArithmeticFusedMemoryCall.activation data'));[exact mm|apply eq_reflexivity|exact cc].
Defined.

(** In the original variable case the compact lookup builds the closure.
    Its actual argument may have any source shape. *)
Definition variable G O s v a A fn X Y u seed g arg T r
 (data:ArithmeticFusedMemoryCall.inputs G O s v X Y u)
 (st:derives G (stored_for true s v)) (memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (mo:derives G (conditions (origin s)))
 (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (current:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
 (ty:derives G (typing (origin s) (arity v) (domain v) (ArithmeticCheckerProgram.unary TVar a) A))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s v) (ArithmeticCheckerProgram.unary TVar a) A fn (pi X Y)))
 (head:derives G (lambda fn))
 (arg_point:derives G (argat s v seed g arg T u X))
 (cl:derives G (classified (interpretation s) r (depth v) (context v) (pi X Y))):
 derives G (result O s v seed g r).
Proof.
 pose (active:=ArithmeticFusedMemoryCall.activation data).
 pose (started:=ArithmeticFusedCapturedActivation.started active).
 eapply (run G O s v fn X Y u seed g arg T r data arg_point cl).
 eapply ArithmeticFusedCapturedSlotOriginReturn.fresh;[exact started|exact current|].
 eapply imp_elim;[eapply imp_elim;[|apply ArithmeticTypedLiftFresh.variable_not_lambda]|exact head].
 exact (ArithmeticFusedCapturedSlotOriginCapture.variable G O s v a A fn (pi X Y) (ArithmeticFusedMemoryCall.size data)
  mo (ArithmeticFusedCapturedActivation.original active) (ArithmeticFusedCapturedActivation.funded active)
  reserve started st memory ty out).
Defined.
End ArithmeticFusedCapturedSlotOriginCall.
Print Assumptions ArithmeticFusedCapturedSlotOriginCall.run.
Print Assumptions ArithmeticFusedCapturedSlotOriginCall.variable.
