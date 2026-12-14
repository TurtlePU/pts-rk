(** Read the beta body's and its classifier's selected endpoints in the
    actual source window. The original cubic reserve funds the three clocks. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticSourceBetaDirect ArithmeticSourceTypedEndpoint ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticSourceBinderTrip ArithmeticSourceBinderDomain
 ArithmeticSourceBetaWindow ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceReadbackWindow ArithmeticSourceWindowBudget ArithmeticTypedSourceSuperStripBudget
 ArithmeticTypedSourceLocalSweeps ArithmeticBoundedDigits ArithmeticTowerFixedIteration ArithmeticSourceBetaChildren ArithmeticTypedSourceBetaDispatch
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassBounds ArithmeticTypedModelSyntax.
Module ArithmeticSourceBetaDirectWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation args:=ArithmeticSourceBetaChildren.params.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation win:=ArithmeticTypedSourceParallelFunding.window.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Definition budget G e mid stop v r (SG:derives G (supplied e)) (O:derives G (ends e stop))
 (W:derives G (win e mid stop 1434 (Succ r))) (V:derives G (digitF (e 6)(e 5)(final mid r) v)):derives G (Le (iterate 1356 v) (seed stop)).
Proof.
 assert (H:derives G (Le (adv 1356 (final mid r)) (index stop))) by
 (apply (ArithmeticTypedSourceSuperStripBudget.margin 1356 1356 ltac:(lia) G (adv 384 (index mid)) (Succ r)(Succ r));[apply reflexive|eapply and_left;exact W]).
 eapply transitive;[eapply (ArithmeticSourceWindowBudget.repeated 1356 G (e 3)(e 4)(e 5)(e 6)(final mid r)(index stop));[exact SG|exact H|do 2 eapply and_left;exact O|exact V|eapply and_left;eapply and_right;eapply and_left;exact O]|eapply and_right;exact O].
Defined.
Theorem beta G (e:fs) a b c r d i k w (p wa wc wt wx:fs) v q j h u z (Tr:ArithmeticSourceBinderTrip.trip G e a b d i k w)
 (O:derives G (ArithmeticSourceBetaWindow.origin e a b c r d p)) (Basis:derives G (ArithmeticSourceBinderDomain.basis false e a d p))
 (R:derives G (ArithmeticSourceBetaChildren.raw e d p)) (DA:derives G (ArithmeticTypedSourceBetaDispatch.domain (at_model w) (args p) wa))
 (DC:derives G (ArithmeticTypedSourceBetaDispatch.cod (at_model w) (args p) wa wc)) (DT:derives G (ArithmeticTypedSourceBetaDispatch.body (at_model w) (args p) wa wt))
 (DX:derives G (ArithmeticTypedSourceBetaDispatch.argument (at_model w) (args p) wx)) (F:derives G (ready v q)) (V:derives G (digitF (e 6)(e 5)(final w (p 12)) v))
 (H:derives G (next (share v q) (p 2)(wt 7)(wx 7) j (p 12) u)) (K:derives G (next (share v q) (p 2)(wc 7)(wx 7) h (p 12) z))
 (T:derives G (typed (at_model b) (p 2)(p 3) u z (p 13))):derives G (ArithmeticSourceBetaDirect.answer (at_model b) p).
Proof.
 pose proof (ArithmeticSourceBinderTrip.segment Tr) as sg;pose proof (ArithmeticSourceBinderTrip.body_paid Tr) as paid;pose proof (ArithmeticSourceBinderTrip.last Tr) as last.
 pose proof (ArithmeticTypedSourceParallelFunding.beta G 1434 ltac:(lia) e a b c r d i k w p Tr O Basis) as w1.
 pose proof (ArithmeticTypedSourceParallelFunding.beta G 1178 ltac:(lia) e a b c r d i k w p Tr O Basis) as w2.
 pose proof (budget _ _ _ _ _ _ sg last w1 V) as B;pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ sg paid last w2 V) as C.
 eapply (ArithmeticSourceBetaDirect.from_histories G e (at_model w) (at_model b) d p wa wc wt wx v q j h u z);
 [eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid|eapply and_left;do 2 eapply and_right;eapply and_left;exact last|get Basis|exact F|
 |get C|get C|eapply transitive;[exact B|apply ArithmeticTypedModelSyntax.syntax_cover]|eapply transitive;[exact B|apply ArithmeticTypedModelSyntax.normal_cover]|
 get Basis|exact R|exact DA|exact DC|exact DT|exact DX|exact H|exact K|exact T].
 eapply transitive;[eapply and_left;eapply and_right;exact paid|];eapply transitive;[eapply and_right;eapply and_left;exact paid|].
 eapply transitive;[apply ArithmeticTypedModelSyntax.syntax_cover|eapply and_left;exact C].
Qed.
End ArithmeticSourceBetaDirectWindow.
Print Assumptions ArithmeticSourceBetaDirectWindow.beta.
