(** An older captured entry below a retained binder. A unit step must both
    reach the extended context and fund the entire remaining observation.
    At the identity path the residual observer can select its full window. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin ArithmeticFusedGradedLookup ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureEntry
 ArithmeticFusedInsertionPaths ArithmeticFusedPathClosure ArithmeticFusedGradedPaths ArithmeticFusedResidualObservation
 ArithmeticFusedResidualVariable ArithmeticFusedCapturedSlots ArithmeticFusedCapturedSlotEdge
 ArithmeticFusedCapturedCompactImage.
Module ArithmeticFusedTerminalProductLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation get:=ArithmeticTypedEnvironmentSyntax.get.
Local Abbreviation slots:=ArithmeticFusedCapturedSlots.slots.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation ext:=(binary GExtend).

Definition successor_cost G e:derives G (Eq (Add one e) (Succ e)).
Proof. eapply transitivity;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticFusedCapturedCompactImage.plus_one]. Defined.

(** Read out an arbitrary older slot with its actual child classifier.
    The parent supplies its grade-one-higher validity and a spare step;
    the child lookup state is built from the ordinary parent grade. *)
Definition older G K Q root e price seed g n D E i u A L0 I y B V
 (target:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (observer:derives G (ArithmeticHereditaryNormalSetup.conditions (out Q)))
 (old:derives G (slots K (out Q) (W.Parameters Q root (Succ e) price) seed (Succ g) n D E))
 (entry:derives G (get K E i u)) (typed:derives G (ty (out Q) n D u A))
 (fund:derives G (L.room Q seed g)) (current:derives G (L.state Q seed g n D))
 (decl:derives G (Le L0 seed))
 (scope:derives G (ArithmeticCheckerFacts.fact (Q.scope_table Q) (Succ (Q.scope_bound Q)) Scope [n;L0]))
 (edge:derives G (W.world (W.Parameters Q root (Succ e) price) one I n D Zero (ext D L0)))
 (left:derives G (off Q Zero one u y)) (right:derives G (off Q Zero one A B))
 (actual:derives G (ty (out Q) (Succ n) (ext D L0) y V)):
 derives G (O.validity (W.Parameters Q root e price) seed (Succ g) (node Zero (Succ n) (ext D L0) y V)).
Proof.
 pose proof (L.extend G Q seed g n D L0 target fund current decl scope) as child.
 pose proof (ArithmeticFusedCapturedCompactImage.plus_one G n) as depth.
 assert (look:derives G (L.state Q seed (Succ g) (Add n one) (ext D L0))).
 { pose proof (eq_subst G (Succ n) (Add n one)
    (L.state (Q.rename_parameters Datatypes.S Q) (shift_term seed) (shift_term (Succ g)) (Var 0) (shift_term (ext D L0)))) as change.
   unfold inst in change;rewrite !L.state_sub,!Q.parameters_inst,!instantiate_shift_term in change.
   exact (change (symmetry _ _ _ depth) child). }
 pose proof (ArithmeticFusedCapturedSlots.use _ _ _ _ _ _ _ _ _ _ _ _ old entry typed) as retained.
 assert (paid:derives G (Le (Add one e) (Succ e))) by
  (eapply left_equality;[apply symmetry,successor_cost|apply reflexive]).
 pose proof (ArithmeticFusedCapturedSlotEdge.step G Q root (Succ e) price seed (Succ g) n D u A
   one I Zero (ext D L0) y B root e retained edge look left right (reflexive G root) paid) as p.
 eapply (ArithmeticFusedCapturedSlots.chosen G (out Q) (W.Parameters Q root e price) seed (Succ g)
    (Succ n) (ext D L0) y B);[exact observer|apply eq_reflexivity| | |exact actual].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ p)].
   split;[exact depth|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply (ArithmeticFusedResidualVariable.move_root _ _ _ _ (Add n one) _ y B);[exact depth|apply eq_reflexivity|apply eq_reflexivity|exact (and_right _ _ _ p)].
Defined.

(** Keeping the parent's window, including its public endpoint, fails the
    exact charge of CapturedSlotEdge.step for this same unit insertion. *)
Definition full_window G p seed g n D y V
 (valid:derives G (O.validity p seed g (node Zero n D y V)))
 (bounded_node:derives G (Le (node Zero n D y V) (ArithmeticFusedInsertionPaths.limit p))):
 derives G (And (W.all p n D y V) (Not (Le (Add one (W.reach p)) (W.reach p)))).
Proof.
 apply and_intro.
 - apply O.at_zero;eapply O.observe;[exact valid|apply ArithmeticFusedPathClosure.identity;exact bounded_node].
 - apply imp_intro;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply left_equality;[apply successor_cost|apply here].
Defined.
End ArithmeticFusedTerminalProductLift.
Print Assumptions ArithmeticFusedTerminalProductLift.older.
Print Assumptions ArithmeticFusedTerminalProductLift.full_window.
