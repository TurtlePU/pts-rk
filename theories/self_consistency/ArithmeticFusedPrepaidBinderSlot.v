(** Spend the credit of a stored value at an actual binder. The bounded
    witnesses include one insertion table and both shifted output codes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup ArithmeticTypingOffsetInsertion
 ArithmeticOffsetShiftEnvelopes ArithmeticOffsetContextData ArithmeticFiniteSetActions ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow
 ArithmeticFusedCapturedOutputOffsets ArithmeticFusedCapturedSlotWitness ArithmeticFusedCapturedSlots ArithmeticFusedCapturedCompactImage
 ArithmeticFusedResidualObservation ArithmeticFusedInsertionPaths ArithmeticFusedGradedLookup ArithmeticFusedGradedFunding
 ArithmeticFusedTerminalProductLift ArithmeticFusedTerminalProductSorts ArithmeticFusedPrepaidBinderWorld.
Module ArithmeticFusedPrepaidBinderSlot.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module B:=ArithmeticFusedPrepaidBinderWorld.ArithmeticFusedPrepaidBinderWorld.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module V:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module U:=ArithmeticFusedCapturedSlotWitness.ArithmeticFusedCapturedSlotWitness.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation s0:=(unary TSort (nc 0)).
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation valid P seed g n D u A:=(V.validity P seed g (node Zero n D u A)).
Local Abbreviation cap P:=(ArithmeticFiniteSetActions.capacity (Succ (Q.context_bound P))).
Local Abbreviation rn:=shift_term.
Definition crossing P root e price seed g n D A u T:=
 let p:=W.Parameters P root (Succ e) price in
 let dest:=ext (rn D) (rn A) in
 ArithmeticBoundedQuantifierBlocks.exists_block 1 (cap P)
 (And (W.world (W.ren S p) one (Var 0) (rn n) (rn D) Zero dest)
 (U.result (Q.rename_parameters S P) (rn root) (rn e) (rn price) (rn seed) (rn g)
     (Add (rn n) one) dest Zero one (rn u) (rn T))).
Definition spend G P root e price seed g n D A u T
 (model:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (table:derives G (B.selected (W.Parameters P root (Succ e) price) n D A))
 (held:derives G (valid (W.Parameters P root (Succ e) price) seed g n D u T))
 (child:derives G (L.state P seed g (Add n one) (ext D A)))
 (scopes:derives G (And (sc P n u) (sc P n T))):
 derives G (crossing P root e price seed g n D A u T).
Proof.
 pose proof (renaming _ _ S model) as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof (renaming _ _ S held) as hh;rewrite V.validity_ren,ArithmeticFusedInsertionPaths.node_ren in hh.
 pose proof (renaming _ _ S child) as cc;rewrite L.state_ren,ArithmeticBinaryConstructors.binary_rename in cc.
 pose proof (renaming _ _ S scopes) as ss;cbn [rename_formula] in ss;rewrite !ArithmeticTypingOffsetOrigin.type_scope_rename in ss.
 unfold crossing;eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact table].
 apply and_intro;[apply here|].
 eapply (U.realize _ (Q.rename_parameters S P) (rn root) (Succ (rn e)) (rn price)
  (rn seed) (rn g) (rn n) (rn D) (rn u) (rn T) one (Var 0) Zero (ext (rn D) (rn A))).
 - do 2 apply under;exact hh.
 - apply here.
 - do 2 apply under;exact cc.
 - apply reflexive.
 - eapply left_equality;[apply symmetry,ArithmeticFusedTerminalProductLift.successor_cost|apply reflexive].
 - apply U.choose,and_intro; eapply (ArithmeticFusedCapturedOutputOffsets.at_world _
      (W.ren S (W.Parameters P root (Succ e) price)) (rn n) (rn D) one (Var 0) Zero (ext (rn D) (rn A)));
     [do 2 apply under;exact mm|apply here|do 2 apply under;exact (and_left _ _ _ ss)|
      do 2 apply under;exact mm|apply here|do 2 apply under;exact (and_right _ _ _ ss)].
Defined.
Section Physical.
Context (G:list formula) (s:setup) (v:frame) (w Z e g:term) (r:R.ready G s v w Z)
 (paid:derives G (Le (Succ e) (remaining v))).
Let st:=R.facts r R.Started.
Let m:=ArithmeticFusedFutureWindow.prefix G s v st.
Let n:=depth v. Let D:=context v. Let P:=target s.
Let seed:=ArithmeticFusedGradedFunding.seed s.
Let price:=W.price (ArithmeticFusedFutureGuardedFrame.worlds s v).
Let world:=W.Parameters P (target_depth v) (Succ e) price.
Definition stored A u T E i (table:derives G (B.selected world n D A))
 (fund:derives G (L.room P seed g)) (parent:derives G (L.state P seed g n D))
 (ba:derives G (Le A seed)) (low:derives G (ArithmeticCheckerFacts.fact (Q.scope_table P) (Succ (Q.scope_bound P)) Scope [n;A]))
 (all:derives G (ArithmeticFusedCapturedSlots.slots (K s) (interpretation s) world seed (Succ g) n D E))
 (get:derives G (ArithmeticTypedEnvironmentSyntax.get (K s) E i u)) (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (interpretation s) n D u T))
 (scopes:derives G (And (sc P n u) (sc P n T))):
 derives G (crossing P (target_depth v) e price seed (Succ g) n D A u T).
Proof.
 pose proof (L.extend G P seed g n D A m fund parent ba low) as child.
 eapply spend;[exact m|exact table|eapply ArithmeticFusedCapturedSlots.use;[exact all|exact get|exact typed]| |exact scopes].
 pose proof (eq_subst G (Succ n) (Add n one)
   (L.state (Q.rename_parameters S P) (rn seed) (rn (Succ g)) (Var 0) (rn (ext D A)))) as move.
 unfold inst in move;rewrite !L.state_sub,!Q.parameters_inst,!instantiate_shift_term in move.
 exact (move (symmetry _ _ _ (ArithmeticFusedCapturedCompactImage.plus_one G n)) child).
Defined.
End Physical.
End ArithmeticFusedPrepaidBinderSlot.
Print Assumptions ArithmeticFusedPrepaidBinderSlot.stored.
