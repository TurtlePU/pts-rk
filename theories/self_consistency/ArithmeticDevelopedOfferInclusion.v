(** Each old application question supplies the same concrete operator
    and the same two prices when more questions are granted. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFusedOccurrenceCopyOffers ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticOccurrenceRouteAlternatives ArithmeticDevelopedQueryInclusion ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOfferInclusion.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rn:=rename_term.
Local Abbreviation included:=ArithmeticDevelopedQueryInclusion.included. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation lang:=ArithmeticFusedOccurrenceCopyOffers.language. Local Abbreviation branch:=ArithmeticOccurrenceRouteAlternatives.branch.
Local Abbreviation local:=ArithmeticFusedOccurrenceCopyMotive.local. Local Abbreviation offers:=ArithmeticFusedOccurrenceCopyOffers.offers.
Theorem witness Q R(inc:included Q R) G p t l n u a(H:derives G(branch(lang Q)true p t l n u a)):
 derives G(branch(lang R)true p t l n u a).
Proof. eapply(ArithmeticOccurrenceRouteAlternatives.open_branch (lang Q)G true p t l n u a);[exact H|].
 intros J f s m B O;rewrite ArithmeticOccurrenceRouteAlternatives.branch_ren.
 pose(C:=and_intro _ _ _ (and_left _ _ _ O)(inc _ _ _ _ _ _ _ (and_right _ _ _ O))).
 pose(alt:=ArithmeticOccurrenceRouteAlternatives.pack (lang R)J true (rr f p)(rn f t)(rn f l)(rn f n)(rn f u)(rn f a)s B C).
 eapply or_elim;[exact alt|apply here|apply here].
Qed.
Theorem at_node G Q R(inc:included Q R)p n t l(H:derives G(local(fixed Q)p n t l)):derives G(local(fixed R)p n t l).
Proof. apply and_intro;[apply imp_intro;eapply(witness _ _ (ArithmeticDevelopedQueryInclusion.lift Q R inc));eapply imp_elim;[apply under;eapply and_left;exact H|apply here]|apply ArithmeticFusedOccurrenceCopyCanonicalQuery.response]. Qed.
End ArithmeticDevelopedOfferInclusion.
Print Assumptions ArithmeticDevelopedOfferInclusion.at_node.
