(** Retain graded lookup on a returned closure's own environment. At the
    initial capture every entry is a variable. Appended arguments need
    only their actual graded worker result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import
 StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame ArithmeticFusedGradedLookup ArithmeticFusedCapturedMemory
 ArithmeticFusedCapturedSlots ArithmeticFusedCapturedSlotOrigin ArithmeticFusedCapturedCapsule ArithmeticFusedCapturedOrigin
 ArithmeticFusedClosureIndex ArithmeticFusedClosureEnvironment ArithmeticFusedClosureClassifiers ArithmeticFusedResidualResult
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedCapturedActivation ArithmeticFusedCapturedContractionBody
 ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticWorkerBodyParallelResetGrade ArithmeticOffsetIdentityBudget
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureMapChoice ArithmeticFusedComputedArgument ArithmeticFusedRankOneReplaySyntax.
Module ArithmeticFusedCapturedSlotOriginReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation old_point:=ArithmeticFusedCapturedMemory.origin_point.
Local Abbreviation box:=ArithmeticFusedCapturedMemory.origin_box.
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation off:=ArithmeticTypingOffsetParameters.up_parameters.
Local Abbreviation wu:=ArithmeticFusedFutureGuardedWorld.up0.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation slots:=ArithmeticFusedCapturedSlots.slots.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].

Definition point O K J P Q W m tick seed g n D u V q k C E t B:=
 And (old_point O K P Q m tick n D u V q k C E t B) (slots K J W seed g n D E).
Definition origin O K J P Q W m tick seed g n D u V:=exists_block 6 (box O m)
 (point (up_parameters 6 O) (up_parameters 6 K) (up_parameters 6 J) (off 6 P) (off 6 Q) (wu 6 W)
 (up 6 m) (up 6 tick) (up 6 seed) (up 6 g) (up 6 n) (up 6 D) (up 6 u) (up 6 V)
 (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma slots_sub K J W seed g n D E f:subst_formula f (slots K J W seed g n D E)=
 slots (subst_parameters f K) (subst_parameters f J) (ArithmeticFusedFutureGuardedWorld.sub f W)
 (sb f seed) (sb f g) (sb f n) (sb f D) (sb f E).
Proof. unfold slots,ArithmeticFusedCapturedSlots.slots;rewrite ArithmeticUniversalBlocks.block_subst,
 ArithmeticFusedCapturedSlots.point_sub,!up_parameters_subst,ArithmeticFusedFutureGuardedWorld.sub_up,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma origin_ren O K J P Q W m tick seed g n D u V f:rename_formula f (origin O K J P Q W m tick seed g n D u V)=
 origin (rename_parameters f O) (rename_parameters f K) (rename_parameters f J) (pr f P) (pr f Q)
 (ArithmeticFusedFutureGuardedWorld.ren f W) (rn f m) (rn f tick) (rn f seed) (rn f g) (rn f n) (rn f D) (rn f u) (rn f V).
Proof. unfold origin,point;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticFusedCapturedMemory.origin_box_ren;
 cbn [rename_formula];rewrite ArithmeticFusedCapturedMemory.origin_point_ren,ArithmeticFusedCapturedSlots.slots_ren,
 !up_parameters_rename,!ArithmeticTypingOffsetParameters.up_parameters_rename,ArithmeticFusedFutureGuardedWorld.ren_up,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma origin_sub O K J P Q W m tick seed g n D u V f:subst_formula f (origin O K J P Q W m tick seed g n D u V)=
 origin (subst_parameters f O) (subst_parameters f K) (subst_parameters f J) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (ArithmeticTypingOffsetParameters.subst_parameters f Q) (ArithmeticFusedFutureGuardedWorld.sub f W)
 (sb f m) (sb f tick) (sb f seed) (sb f g) (sb f n) (sb f D) (sb f u) (sb f V).
Proof. unfold origin,point;rewrite ArithmeticGroundHornSyntax.block_subst,ArithmeticFusedCapturedMemory.origin_box_sub;
 cbn [subst_formula];rewrite ArithmeticFusedCapturedMemory.origin_point_sub,slots_sub,
 !up_parameters_subst,!ArithmeticTypingOffsetParameters.up_parameters_subst,ArithmeticFusedFutureGuardedWorld.sub_up,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma origin_bounded O K J P Q W m tick seed g n D u V:bounded (origin O K J P Q W m tick seed g n D u V).
Proof. apply exists_bounded,bounded_and;[apply ArithmeticFusedCapturedMemory.origin_point_bounded|apply ArithmeticFusedCapturedSlots.slots_bounded]. Qed.

Definition fresh G O s v P Q m tick seed g u V (started:derives G (start s v))
 (st:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (depth v) (context v)))
 (captured:derives G (ArithmeticFusedCapturedSlotOrigin.origin O (K0 s) P Q m tick (depth v) (context v) u V)):
 derives G (origin O (K0 s) (interpretation s) P Q (worlds s v) m tick seed g (depth v) (context v) u V).
Proof.
 pose (L:=box O m).
 pose proof (push 6 L G _ started) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 6 L G _ st) as ss;unfold raise in ss;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren in ss.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact captured]. apply and_intro;[eapply and_left;apply here|].
 pose (f:=fun i=>6+i);pose (s':=move_setup f s);pose (v':=move_frame f v).
 change (wu 6 (worlds s v)) with (ArithmeticFusedFutureGuardedWorld.ren f (worlds s v)).
 rewrite ArithmeticFusedFutureGuardedFrame.worlds_ren.
 change (up_parameters 6 (interpretation s)) with (rename_parameters f (interpretation s));rewrite interp_ren.
 eapply (ArithmeticFusedCapturedSlotOrigin.slots _ s' v' (up 6 seed) (up 6 g) (Var 2));
 [apply under;exact hh|apply under;exact ss|eapply and_right;apply here].
Defined.
Definition forget G O K J P Q W m tick seed g n D u V (h:derives G (origin O K J P Q W m tick seed g n D u V)):
 derives G (ArithmeticFusedCapturedMemory.origin O K P Q m tick n D u V).
Proof. eapply ArithmeticBoundedBlockMapping.map_block;[eapply and_left;apply here|exact h]. Defined.

Definition capsule G O K J P Q W m q tick seed g k C n D E t B b r y V
 (cap:derives G (ArithmeticFusedCapturedCapsule.point O K J P Q m q tick k C n D E t B b r y V))
 (limit:derives G (Le q m)) (at_E:derives G (slots K J W seed g n D E)) (head:derives G (lambda y)):
 derives G (origin O K J P Q W m tick seed g n D y V).
Proof.
 pose proof (and_left _ _ _ cap) as ret.
 pose proof (imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ ret)) head) as src.
 pose proof (ArithmeticFusedCapturedCapsule.environment G O K J P Q m q tick k C n D E t B b r y V cap head) as env.
 pose proof (and_left _ _ _ (and_left _ _ _ ret)) as outputs.
 eapply (ArithmeticFusedCapturedSlotOrigin.pack G O K P Q m tick n D y V q k C E t B).
 - apply and_intro;[exact limit|apply and_intro;[eapply and_right;eapply and_right;exact cap|]].
   apply and_intro;[exact env|apply and_intro;[field src|apply and_intro;[field src|apply and_intro]]].
   + eapply ArithmeticBoundedBlockMapping.map_block;[eapply and_left;apply here|field src].
   + apply and_intro;[eapply and_left;exact outputs|eapply and_left;eapply and_right;exact outputs].
 - rewrite slots_sub,!parameters_assign,ArithmeticFusedFutureGuardedWorld.sub_assign,!ArithmeticLocalAssignments.assign_up;exact at_E.
Defined.

Definition returned O K J P Q W m q tick seed g k C n D E t B b r y V:=And
 (ArithmeticFusedCapturedMemory.answer_point O K J P Q m q tick k C n D E t B b r y V)
 (Imp (lambda y) (origin O K J P Q W m tick seed g n D y V)).
Definition answer O K J P Q W m q tick seed g L k C n D E t B b r:=exists_block 2 L
 (returned (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 J) (off 2 P) (off 2 Q) (wu 2 W)
 (up 2 m) (up 2 q) (up 2 tick) (up 2 seed) (up 2 g) (up 2 k) (up 2 C) (up 2 n) (up 2 D)
 (up 2 E) (up 2 t) (up 2 B) (up 2 b) (up 2 r) (Var 1) (Var 0)).
Lemma answer_bounded O K J P Q W m q tick seed g L k C n D E t B b r:bounded (answer O K J P Q W m q tick seed g L k C n D E t B b r).
Proof. apply exists_bounded,bounded_and;[apply ArithmeticFusedCapturedMemory.answer_point_bounded|].
 apply bounded_imp;[apply lambda_bounded|apply origin_bounded]. Qed.

Definition from_capsule G O K J P Q W m q tick seed g L k C n D E t B b r
 (out:derives G (ArithmeticFusedCapturedCapsule.result O K J P Q m q tick L k C n D E t B b r))
 (limit:derives G (Le q m)) (at_E:derives G (slots K J W seed g n D E)):
 derives G (answer O K J P Q W m q tick seed g L k C n D E t B b r).
Proof.
 pose proof (push 2 L G _ limit) as room.
 pose proof (push 2 L G _ at_E) as ss;unfold raise in ss;rewrite ArithmeticFusedCapturedSlots.slots_ren in ss.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact out]. apply and_intro.
 - apply and_intro;[eapply and_left;apply here|apply imp_intro].
   eapply (ArithmeticFusedCapturedMemory.remember _ (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 J)
    (off 2 P) (off 2 Q) (up 2 m) (up 2 q) (up 2 tick) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E)
    (up 2 t) (up 2 B) (up 2 b) (up 2 r) (Var 1) (Var 0));[apply under,here|do 2 apply under;exact room|apply here].
 - apply imp_intro;eapply (capsule _ (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 J) (off 2 P) (off 2 Q)
   (wu 2 W) (up 2 m) (up 2 q) (up 2 tick) (up 2 seed) (up 2 g) (up 2 k) (up 2 C) (up 2 n) (up 2 D)
   (up 2 E) (up 2 t) (up 2 B) (up 2 b) (up 2 r));
   [apply under,here|do 2 apply under;exact room|do 2 apply under;exact ss|apply here].
Defined.
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation lam:=(ArithmeticCheckerProgram.binary TLam).
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi).
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Section Body.
Context (G:list formula) (O:parameters) (P:ArithmeticTypingOffsetParameters.parameters) (s:setup)
 (v:ArithmeticFusedFutureFrameEntries.frame) (fn q k C E ann body B r Cod a av b bv X Z u seed g arg T:term)
 (H:ArithmeticFusedCapturedActivation.requirements G O s v)
 (size:bound s=ArithmeticFusedFutureMapChoice.visible (width s) (duration s))
 (MEM:derives G (point O (K0 s) (interpretation s) P (ArithmeticFusedCapturedPrefix.target s v) (worlds s v)
 (bound s) (tick v) seed g (depth v) (context v) fn (pi X Z) q k C E (lam ann body) B))
 (GR:derives G (ArithmeticWorkerBodyParallelResetGrade.fields O k C ann body B r Cod a av b bv))
 (M:derives G (ArithmeticFusedFutureWorldEnvironment.initial (local s v)))
 (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (bound s)))
 (ARG:derives G (ArithmeticFusedComputedArgument.atom (local s v) u X))
 (BP:derives G (Le (pi X Z) (val (bound s)))).

Context (argument:derives G (ArithmeticFusedResidualResult.point (local s v) (worlds s v) seed g arg T u X)).
Let Q:=ArithmeticFusedCapturedPrefix.target s v.
Let original:=and_left _ _ _ MEM.
Let start0:=ArithmeticFusedCapturedActivation.started H.

Definition total:derives G (answer O (K0 s) (interpretation s) P Q (worlds s v) (bound s)
 (Succ q) (tick v) seed g (ArithmeticFusedCapturedNumerics.width O s)
 (Succ k) (ext C ann) (depth v) (context v) (ext E u) body Cod b r).
Proof.
 pose proof (ArithmeticFusedCapturedContractionBody.inputs G O P s v fn q k C E ann body B r Cod a av b bv X Z u
   H size original GR M PA ARG BP) as in0.
 pose proof (ArithmeticFusedCapturedContractionBody.envelope G O P s v fn q k C E ann body B r Cod a av b bv X Z u
   H size original GR M PA ARG BP) as env.
 eapply from_capsule.
 - eapply (ArithmeticFusedCapturedCapsule.total G O P s v (Succ q) (Succ k) (ext C ann) (ext E u) body Cod b bv r);
   [exact in0|eapply and_right;exact env|apply ArithmeticFusedClosureIndex.live_append;field original].
 - eapply and_left;eapply and_left;exact in0.
 - eapply (ArithmeticFusedCapturedSlots.append _ (K0 s) (interpretation s) (worlds s v) seed g (depth v) (context v) E u X);
   [exact (ArithmeticFusedCapturedNumerics.worker_conditions _ _ _ start0)|
    exact (ArithmeticFusedFutureGuardedCompletion.target_model _ _ _ start0)|eapply and_right;exact MEM|
    field (and_left _ _ _ (and_left _ _ _ argument))|exact (and_right _ _ _ (and_right _ _ _ argument))].
Defined.
End Body.
End ArithmeticFusedCapturedSlotOriginReturn.
Print Assumptions ArithmeticFusedCapturedSlotOriginReturn.fresh.
Print Assumptions ArithmeticFusedCapturedSlotOriginReturn.from_capsule.
Print Assumptions ArithmeticFusedCapturedSlotOriginReturn.total.
