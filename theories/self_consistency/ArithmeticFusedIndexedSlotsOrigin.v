(** Original and mapped producers of declaration-indexed slots. The value
    and classifier of the joint witness agree with the two named rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryFunctionality ArithmeticEnvironmentLookupFunctionality
 ArithmeticFusedBinderAssembly ArithmeticJointEnvironment ArithmeticFusedIndexedSlots ArithmeticFusedCapturedSlots ArithmeticFusedPrepaidMappedSlot
 ArithmeticFusedCapturedSupportedEntries ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedFrame ArithmeticWorkerConstructionSetup ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedIndexedSlotsOrigin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module I:=ArithmeticFusedIndexedSlots.ArithmeticFusedIndexedSlots.
Module J:=ArithmeticJointEnvironment.ArithmeticJointEnvironment.
Module H:=ArithmeticFusedCapturedSupportedEntries.ArithmeticFusedCapturedSupportedEntries.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation rn:=rename_term.
Definition typed_witness G S0 K N L k C n D E i A y B (mk:derives G (conditions K))
 (choose:derives G (J.witness S0 K N L Zero k C n D E i A)) (get_y:derives G (get K E i y)) (class:derives G (replaced K Zero n E A B)):
 derives G (typing N n D y B).
Proof.
 eapply (eliminate 2 L);[|exact choose];unfold raise;rewrite typing_rename.
 pose (f:=fun j:nat=>2+j).
 match goal with |-derives ?M _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 L G _ : ArithmeticFusedZeroFrameWitnesses.move G M f) end.
 pose proof (mv _ mk) as mm;rewrite conditions_rename in mm.
 pose proof (mv _ get_y) as gy;rewrite get_rename in gy.
 pose proof (mv _ class) as cb;rewrite replaced_rename in cb.
 match goal with |-derives (?a::?ctx) _=>pose proof (here ctx a) as chosen end.
 pose proof (and_left _ _ _ chosen) as gu;pose proof (and_left _ _ _ (and_right _ _ _ chosen)) as cv.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ chosen))) as ty.
 pose proof (ArithmeticEnvironmentLookupFunctionality.lookup_unique _ _ _ _ _ _ _ _ _ (worker_model _ _ mm) gu gy) as ey.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique _ _ _ _ _ _ _ _ (ArithmeticFusedBinderAssembly.functional _ _ mm) cv cb) as eb.
 eapply ArithmeticFactTransport.transport;[|exact ty].
 repeat first [split|apply eq_reflexivity|exact ey|exact eb|exact tt].
Defined.
Definition typed G O K N L k C n D E i A y B (mk:derives G (conditions K))
 (env:derives G (J.environment O K N L Zero k C n D E)) (bi:derives G (Le (Succ i) k))
 (lk:derives G (lookup O C i A)) (get_y:derives G (get K E i y)) (class:derives G (replaced K Zero n E A B)):
 derives G (typing N n D y B).
Proof. eapply typed_witness;[exact mk|exact (J.use G O K N L Zero k C n D E i A env bi lk)|exact get_y|exact class]. Defined.
Definition from_universal G O K N L Q seed g k C n D E (mk:derives G (conditions K))
 (env:derives G (J.environment O K N L Zero k C n D E)) (slots:derives G (ArithmeticFusedCapturedSlots.slots K N Q seed g n D E)):
 derives G (I.slots O K Q seed g k C n D E).
Proof.
 apply I.introduce;intros M f mv i A y B bi lk gy cb.
 pose proof (mv _ mk) as mm;rewrite conditions_rename in mm.
 pose proof (mv _ env) as en;rewrite J.environment_rename in en.
 pose proof (mv _ slots) as ss;rewrite ArithmeticFusedCapturedSlots.slots_ren in ss.
 eapply ArithmeticFusedCapturedSlots.use;[exact ss|exact gy|eapply typed;[exact mm|exact en|exact bi|exact lk|exact gy|exact cb]].
Defined.
Local Abbreviation K0 p:=(ArithmeticWorkerConstructionSetup.source (worker (H.owner p))).
Local Abbreviation q p:=(W.Parameters (target (H.owner p)) (target_depth (H.stage p)) (H.residual p)
 (W.price (ArithmeticFusedFutureGuardedFrame.worlds (H.owner p) (H.stage p)))).
Definition indexed G p w Z (r:H.available G p w Z):derives G
 (I.slots (H.observer p) (K0 p) (q p) (H.seed p) (H.grade p) (H.count p) (H.original p)
 (Succ (depth (H.stage p))) (H.destination p) (H.mapped p)).
Proof.
 apply I.introduce;intros M f mv i A y B bi lk gy cb.
 pose proof (H.transport G M f p w Z mv r) as rr.
 unfold I.result,W.ren;cbn [W.core W.root W.reach W.price];rewrite target_ren.
 exact (ArithmeticFusedPrepaidMappedSlot.aligned M (H.ren f p) (rn f w) (rn f Z) rr i A y B bi lk gy cb).
Defined.
End ArithmeticFusedIndexedSlotsOrigin.
Print Assumptions ArithmeticFusedIndexedSlotsOrigin.from_universal.
Print Assumptions ArithmeticFusedIndexedSlotsOrigin.indexed.
