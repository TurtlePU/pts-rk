(** Restart a captured slot at the actual inner cutoff. The term and
    its type use the same insertion table. The charge leaves any smaller
    residual reach affordable. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetOrigin
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureEntry ArithmeticFusedGradedLookup
 ArithmeticFusedGradedPaths ArithmeticFusedPathClosure ArithmeticFusedInsertionPaths
 ArithmeticFusedResidualObservation ArithmeticFusedResidualReentry ArithmeticFusedCapturedSlots
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedCompletion
 ArithmeticFusedEnvironmentWidth ArithmeticWorkerConstructionSetup ArithmeticFusedCapturedMemory.
Module ArithmeticFusedCapturedSlotEdge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module V:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module R:=ArithmeticFusedResidualReentry.ArithmeticFusedResidualReentry.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation envs:=ArithmeticFusedCapturedSlots.slots.
Local Abbreviation wp:=W.Parameters.
Local Abbreviation valid Q seed g n D u A:=(V.validity Q seed g (node Zero n D u A)).
Local Abbreviation world:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).

Definition step G Q root reach price seed g n D u A d I k X y B root' e
 (old:derives G (valid (wp Q root reach price) seed g n D u A))
 (world0:derives G (W.world (wp Q root reach price) d I n D k X))
 (lookup:derives G (ArithmeticFusedGradedLookup.state Q seed g (Add n d) X))
 (subject:derives G (off Q k d u y)) (classifier0:derives G (off Q k d A B))
 (protected:derives G (Le root root')) (paid:derives G (Le (Add d e) reach)):
 derives G (And (ty (ArithmeticFusedFutureEntry.readout Q) (Add n d) X y B)
 (valid (wp Q root' e price) seed g (Add n d) X y B)).
Proof.
 pose (W0:=wp Q root reach price).
 assert (ask:derives G (W.possible W0 n D u A d I k X y B))
   by (apply and_intro;[exact world0|apply and_intro;assumption]).
 assert (edge:derives G (P.possible W0 seed g n D u A d I k X y B))
   by (apply and_intro;[apply and_intro;[exact ask|exact (and_right _ _ _ lookup)]|exact (and_left _ _ _ lookup)]).
 assert (charge:derives G (Le (Add Zero d) reach)).
 { eapply left_equality with (s:=d);[apply ArithmeticEquality.symmetry,ArithmeticAdditionOrder.left_zero|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact paid]. }
 pose proof (P.edge _ W0 seed g Zero n D u A d I k X y B charge edge) as path.
 apply and_intro.
 - eapply (V.edge G W0 seed g (node Zero n D u A) Zero n D u A d I k X y B);[exact old|apply ArithmeticFusedPathClosure.identity;exact (and_left _ _ _ path)|exact charge|exact ask].
 - eapply R.reenter_within;[exact protected|exact paid| |exact old].
   eapply R.endpoint;[apply ArithmeticAdditionOrder.left_zero|exact path].
Defined.

Definition slot G s v seed g n D E i u A d I k X y B root' e
 (old:derives G (envs (K0 s) (interpretation s) (world s v) seed g n D E))
 (get:derives G (ArithmeticTypedEnvironmentSyntax.get (K0 s) E i u)) (typed:derives G (ty (interpretation s) n D u A))
 (world0:derives G (W.world (world s v) d I n D k X))
 (lookup:derives G (ArithmeticFusedGradedLookup.state (target s) seed g (Add n d) X))
 (subject:derives G (off (target s) k d u y)) (classifier0:derives G (off (target s) k d A B))
 (protected:derives G (Le (target_depth v) root')) (paid:derives G (Le (Add d e) (remaining v))):
 derives G (And (ty (interpretation s) (Add n d) X y B)
 (valid (wp (target s) root' e (W.price (world s v))) seed g (Add n d) X y B)).
Proof.
 eapply (step G (target s) (target_depth v) (remaining v) (W.price (world s v)) seed g n D u A d I k X y B root' e);[eapply ArithmeticFusedCapturedSlots.use;[exact old|exact get|exact typed]|
  exact world0|exact lookup|exact subject|exact classifier0|exact protected|exact paid].
Defined.
(** A last readout along an ordinary guarded edge uses the identity path at
    its source. It needs no graded lookup state at the queried destination. *)
Definition terminal G s v seed g n D E i u A d I k X y B
 (old:derives G (envs (K0 s) (interpretation s) (world s v) seed g n D E))
 (get:derives G (ArithmeticTypedEnvironmentSyntax.get (K0 s) E i u)) (typed:derives G (ty (interpretation s) n D u A))
 (ask:derives G (W.possible (world s v) n D u A d I k X y B)):
 derives G (ty (interpretation s) (Add n d) X y B).
Proof.
 pose (T:=world s v).
 assert (credit:derives G (Le (Add Zero d) (W.reach T))).
 { eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticAdditionOrder.left_zero|].
   exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ ask)))). }
 pose proof (ArithmeticFusedInsertionPaths.edge _ T Zero n D u A d I k X y B credit ask) as p.
 eapply (V.edge G T seed g (node Zero n D u A) Zero n D u A d I k X y B);
 [eapply ArithmeticFusedCapturedSlots.use;[exact old|exact get|exact typed]|
  apply ArithmeticFusedPathClosure.identity;exact (and_left _ _ _ p)|exact credit|exact ask].
Defined.
End ArithmeticFusedCapturedSlotEdge.
Print Assumptions ArithmeticFusedCapturedSlotEdge.slot.
Print Assumptions ArithmeticFusedCapturedSlotEdge.terminal.
