(** Execute both physical signed children of rule 12. The local service is
    called only at the right-family argument of the second visit. *)
From Stdlib Require Import Arith.PeanoNat List Lia.
From ManuscriptSignedBinders Require Transport AtBody Ticket Finish.
From ManuscriptProductShapes Require Shape.
From ManuscriptAnnotatedEquality Require Fold Query Clock.
From ManuscriptAnnotatedHandlers Require Visits Turn.
From ManuscriptAnchoredApplication Require Visit.
From ManuscriptSignedApplication Require Node.
From ManuscriptFinalConv Require Evidence.
From ManuscriptAnnotatedRefl Require Endpoint.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptArithmeticTyping Require TypingProgram.
From AgreementIntegration Require AgreementProductView.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation U:=(unary TSort).
Local Abbreviation key a p q:=(Transport.root true a p q Zero).
Local Abbreviation occ G e d C s x:=(Agreement.occurrence G(t e)(e 2)d C s x).
Record frame G(e a:env)p q n z:=Frame {
 source:Transport.inputs G true e a p q Zero;
 outer:Visit.frame G e(key a p q)(a 0)n z; inner:Visit.frame G e(key a p q)(a 3)(Succ n)z;
 domain:Visits.leg G e(key a p q)(a 0)(a 1)(a 4)(a 5)(U(a 8))p;
 family:Visits.leg G e(key a p q)(a 3)(ext(a 1)(a 4))(a 6)(a 7)(U(a 9))q
}.
Lemma move G J f e a p q n z (m:mv G J f)(F:frame G e a p q n z):
 frame J(act f e)(act f a)(rn f p)(rn f q)(rn f n)(rn f z).
Proof.
 destruct F as [D A B P Q]. constructor.
 - exact(Transport.move _ _ _ _ _ _ _ _ _ m D).
 - pose proof(Visit.move _ _ _ _ _ _ _ _ m A)as h;rewrite Transport.root_ren in h;exact h.
 - pose proof(Visit.move _ _ _ _ _ _ _ _ m B)as h;rewrite Transport.root_ren in h;exact h.
 - pose proof(Visits.move _ _ _ _ _ _ _ _ _ _ _ m P)as h;rewrite Transport.root_ren,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - pose proof(Visits.move _ _ _ _ _ _ _ _ _ _ _ m Q)as h;rewrite Transport.root_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
Qed.
Theorem body (sync:Transport.service) G e a p q n z bl br(F:frame G e a p q n z)
 (l:occ G e(a 3)(ext(a 1)(a 4))(a 6)bl)(r:occ G e(a 3)(ext(a 1)(a 5))(a 7)br):
 derives G(Ticket.packet(e 5)(e 6)z(Succ n)bl br).
Proof.
 eapply(AtBody.from_slot sync G true e a p q Zero br _ (source _ _ _ _ _ _ _ F)r);intros J f m chosen;rewrite Ticket.moved.
 pose(F':=move _ _ _ _ _ _ _ _ _ m F).
 pose proof(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m l)as left;rewrite ArithmeticBinaryConstructors.binary_rename in left.
 exact(Ticket.visit _ _ _ _ _ _ _ _ _ _ _ _ _ (inner _ _ _ _ _ _ _ F')(family _ _ _ _ _ _ _ F')left chosen).
Qed.

Theorem product (sync:Transport.service) G e a p q n z X Y (F:frame G e a p q n z)
 (L:occ G e(a 0)(a 1)(pi(a 4)(a 6))X)(R:occ G e(a 0)(a 1)(pi(a 5)(a 7))Y)
 (P:Shape.parts G e a X Y):derives G(Evidence.packet(e 5)(e 6)z n X Y).
Proof.
 destruct P as [dl dr bl br LD RD LB RB LX RY].
 pose(F0:=outer _ _ _ _ _ _ _ F).
 pose(dom:=Ticket.visit _ _ _ _ _ _ _ _ _ _ _ _ _ F0(domain _ _ _ _ _ _ _ F)LD RD).
 pose(fam:=body sync _ _ _ _ _ _ _ _ _ F LB RB).
 destruct F0 as [world cap mark rw sw depth].
 pose(next:=Visit.num _ _ _ _ _ _(inner _ _ _ _ _ _ _ F)).
 pose(trace:=Fold.trace _ _ world). pose(entry:=Agreement.entry _ _ _ trace).
 pose(raw:=Fold.receiver _ _ world). pose(six:=Fold.six _ _ world).
 pose(fee:=fun k (small:k<=2^14)=>Clock.positive G(t e)(key a p q)k z small entry cap mark).
 pose(l:=AtBody.retag _ _ _ _ _ _ _ L(ArithmeticEquality.symmetry _ _ _ LX)).
 pose(r:=AtBody.retag _ _ _ _ _ _ _ R(ArithmeticEquality.symmetry _ _ _ RY)).
 pose(left:=ManuscriptAnnotatedRefl.Endpoint.at_receiver _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace depth l l raw six(fee 1280 ltac:(vm_compute;lia))rw sw).
 pose(right:=ManuscriptAnnotatedRefl.Endpoint.at_receiver _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace depth r r raw six(fee 1280 ltac:(vm_compute;lia))rw sw).
 eapply Node.wires;[|exact LX|exact RY].
 eapply(Finish.run _ _ _ _ _ _ _ _ _ _ _ _ _ (it 674(t e 0)) raw six rw sw).
 - exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 next)(ArithmeticTermTowerBounds.increasing 674 G(t e 0))).
 - exact(Turn.full _ _ _ _ _ _ l).
 - exact(Turn.full _ _ _ _ _ _ r).
 - rewrite <-ArithmeticTermTowerBounds.iterate_add. exact(fee (7104+674) ltac:(vm_compute;lia)).
 - exact left.
 - exact right.
 - exact dom.
 - exact fam.
Qed.
Print Assumptions body.
Print Assumptions product.
