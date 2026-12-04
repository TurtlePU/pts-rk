(** Write both physical lookup cases under a product or abstraction. The
    successor uses the formation recovered in the prefix at this binder. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticAdditionOrder ArithmeticBinaryConstructors.
From ManuscriptFaithfulExtension Require Bindings.
From ManuscriptFaithfulPrefix Require Read Offer.
From ManuscriptFaithfulBinderWrites Require Write.
From ManuscriptFaithfulFlexible Require Frame.
From ManuscriptFaithfulBinders Require Opening.
From ManuscriptLookupExtension Require Receiver.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Section UnderBinder.
Context G t tags a c W P V K D E A g b (F:Opening.frame G t tags a c)
 (s:Write.inputs G t tags(t 20)(t 21)W P V K(a 0)(a 1)(a 4)D E A g b)
 (Y y h:term)(chosen:Bindings.offered G t tags a Y y h).

Theorem newest (hit:derives G(row(t 20)(t 21)Lookup[ext(a 1)(a 4);Zero;Y])):
 derives G(Bindings.result W P V K D E A g Zero y h).
Proof.
 eapply(Receiver.tables G(t 20));intros J f m R H raw dim;rewrite Bindings.result_ren.
 pose(site:=Opening.move _ _ _ _ _ _ _ m F).
 pose(writes:=Write.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m s).
 pose(stage:=Opening.staged _ _ _ _ _ _ _ _ site raw dim(reflexive _ _)(Opening.space site)).
 pose(after:=Bindings.next _ _ _ _ _ _ _ _ _ m chosen).
 pose proof(m _ hit)as lk;rewrite fact_rename in lk;cbn [map rename_term]in lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 pose(received:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (reflexive _ _)(Opening.source _ _ _ _ _ site)raw lk).
 pose(eq:=ManuscriptFaithfulFlexible.Frame.newest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stage(reflexive _ _)received(Write.entering writes)after).
 eapply Write.zero;[exact writes|exact after|apply eq_reflexivity|exact eq].
Qed.

Theorem older k X (tail:derives G(row(t 20)(t 21)Lookup[a 1;k;X]))
 (shift:derives G(row(t 20)(t 21)Shift[Zero;X;Y]))
 (donor:derives G(Offer.result t tags(a 0)(a 1)X c)):
 derives G(Bindings.result W P V K D E A g(Succ k)y h).
Proof.
 eapply(Read.from_offer G t tags a c X _ (Opening.child _ _ _ _ _ F)donor).
 intros J f m q R H u p depth x l raw dim inc fee tree ht paid before.
 rewrite Bindings.result_ren.
 pose(site:=Opening.move _ _ _ _ _ _ _ m F).
 pose(writes:=Write.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m s).
 pose(stage:=Opening.staged _ _ _ _ _ _ _ _ site raw dim inc fee).
 pose(after:=Bindings.next _ _ _ _ _ _ _ _ _ m chosen).
 pose proof(m _ shift)as sh;rewrite fact_rename in sh;cbn [map rename_term]in sh.
 pose(received:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc(Opening.source _ _ _ _ _ site)raw sh).
 pose(clock:=ArithmeticAdditionOrder.right_monotone _ _ _ (Succ(rn f c))paid).
 pose(eq:=ManuscriptFaithfulFlexible.Frame.at_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stage tree ht clock received before after).
 pose proof(m _ tail)as lk;rewrite fact_rename in lk;cbn [map rename_term]in lk.
 eapply Write.successor;[exact writes|exact after|apply eq_reflexivity|exact lk|exact before|exact eq].
Qed.
End UnderBinder.
Print Assumptions newest.
Print Assumptions older.
