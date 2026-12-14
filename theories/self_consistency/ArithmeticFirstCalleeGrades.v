(** Exact source and returned lambda component grades for the original
    application of the first selected variable. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticLambdaGradeDecoration ArithmeticSelectedLambdaComparison ArithmeticFirstApplicationRoutes ArithmeticFirstCalleeIdentity ArithmeticSharedApplicationReturn ArithmeticApplicationOccurrenceReturn ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors ArithmeticUniformStampObservers ArithmeticUniformLambdaView ArithmeticUniformRankedNodes ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedGradeFunctionality.
Module ArithmeticFirstCalleeGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation var:=(unary TVar).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation observed:=ArithmeticFirstApplicationRoutes.received.
Local Abbreviation frame:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation observer:=ArithmeticSharedApplicationReturn.observers.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation view:=ArithmeticUniformLambdaView.parts.
Local Abbreviation source:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation marked:=ArithmeticLambdaGradeDecoration.marked.
Local Abbreviation returned:=ArithmeticApplicationOccurrenceReturn.returned.
Local Abbreviation word:=ArithmeticFirstApplicationRoutes.word.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let B:=constr:(and_right _ _ _ A) in get B].
Definition literal G X p n D A t cv i j l h r b d m B u s v l0 r0 a0 b0 c0 h0 j0
 (M:derives G (ready X))(P:derives G (models p))(L:derives G (marked X n D A t cv i j l h r b))
 (H:derives G (view p d m B u s v l0 r0 a0 b0 c0 h0 j0))(T:derives G (Eq(lam B u)(lam A t)))(E:derives G (Eq s(bind cv i l r))):
 derives G (And (Eq i c0)(Eq j b0)).
Proof.
 pose proof (transitivity _ _ _ _ (symmetry _ _ _ E) (and_left _ _ _ H)) as pair.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ pair)) as dom.
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ pair)) as body.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as tgt.
 apply and_intro;[exact dom|].
 eapply (ArithmeticRankedGradeFunctionality.unique G (source X)(pars p) Zero (Succ n) d (Succ m) t r j b b0 j0).
 - get M.
 - get P.
 - eapply and_left;eapply and_right;eapply and_left;do 2 eapply and_right;exact L.
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;exact tgt];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact body|eapply binary_second;exact T].
Qed.
Theorem at_return G X p q obs0 z H (s r:fs) c arg h V C a v y b u j i (ss rr:fs) L A t cv ai bj l lh ll lz R0 d0 g0 l0 r0 av bv c0 h0 j0
 (I:derives G (observed X obs0 s (var c) arg r (bind cv ai l ll) h V C a v (observer p) q z H (frame p 0)(frame p 1) y b u j))
 (T:derives G (tables(frame p)))(M:derives G (ready X))(F:derives G (Le(Succ i) H))
 (O:derives G (returned X q z i (word z s (bind cv ai l ll))(Succ(s 0))(extend(s 1)(s 2))(var c) arg (s 7) r ss rr L))
 (E:derives G (Eq(s 5)(lam A t)))(S:derives G (marked X (s 0)(s 1) A t cv ai bj l lh ll lz))
 (P:derives G (models R0))(R:derives G (view R0 d0 (ss 1)(rr 2)(rr 3)(rr 4)g0 l0 r0 av bv c0 h0 j0)):derives G (And (Eq ai c0)(Eq bj bv)).
Proof.
 pose proof (ArithmeticFirstCalleeIdentity.at_return G X p q obs0 z H s r c arg (bind cv ai l ll) h V C a v y b u j i ss rr L I T M F O) as V0.
 eapply (literal G X R0 (s 0)(s 1) A t cv ai bj l lh ll lz d0 (ss 1)(rr 2)(rr 3)(rr 4)g0 l0 r0 av bv c0 h0 j0);[exact M|exact P|exact S|exact R|eapply transitivity;[get V0|exact E]|get V0].
Qed.
End ArithmeticFirstCalleeGrades.
Print Assumptions ArithmeticFirstCalleeGrades.at_return.
