(** A single fixed query for the entire physical history. Its true
    neutral requests are the offset-closed source requests. A lambda
    answers by its actual ranked interface. The application's local
    role retains the original source request. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticUniformStampObservers ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyShiftQuery.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation canon:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive.
Definition query Q p d n t l i j:=And(Imp(Eq d Zero)(span Q p n t l i j))(Imp(Not(Eq d Zero))(test Q p d n t l i j)).
Definition base Q:=ArithmeticRankedOccurrenceInduction.Motive(query Q)
 (fun p d n t l i j=>ltac:(unfold query;repeat first[apply ArithmeticFusedOccurrenceCopyQuerySpan.span_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded|apply bounded_and|apply bounded_imp|apply bounded_eq|apply bounded_bot]))
 (fun p q d n t l i j E=>ltac:(unfold query;rewrite(ArithmeticFusedOccurrenceCopyQuerySpan.span_ext Q p q _ _ _ _ _ E),(ArithmeticRankedOccurrenceInduction.test_ext Q p q _ _ _ _ _ _ E);reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query,Not;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyQuerySpan.span_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query,Not;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyQuerySpan.span_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity)).
Definition motive Q:=canon(base Q).
Definition enter G Q p n t l i j (H:derives G(span Q p n t l i j)):derives G(key(base Q)true p n t l i j).
Proof. apply and_intro;[apply imp_intro,under;exact H|apply imp_intro,false_elim;eapply imp_elim;[apply here|apply eq_reflexivity]]. Defined.
Theorem extract G Q p n t l i j (B:derives G(Le n(rank p)))(C:derives G(Le t(rank p)))(D:derives G(Le l(rank p)))
 (E:derives G(key(motive Q)true p n t l i j)):derives G(span Q p n t l i j).
Proof. eapply or_elim;[exact E|eapply ArithmeticFusedOccurrenceCopyQuerySpan.seed;[apply under;exact B|apply under;exact C|apply under;exact D|apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;eapply and_right;apply here]|].
 eapply imp_elim;[eapply and_left;eapply and_left;apply here|apply eq_reflexivity]. Qed.
Theorem source G Q p n t l i j (B:derives G(Le n(rank p)))(C:derives G(Le t(rank p)))(D:derives G(Le l(rank p)))
 (E:derives G(key(canon Q)true p n t l i j)):derives G(key(motive Q)true p n t l i j).
Proof. eapply or_elim;[exact E|apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;eapply and_right;apply here|].
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply enter;eapply ArithmeticFusedOccurrenceCopyQuerySpan.seed;apply under;assumption|eapply imp_elim;[eapply and_right;apply here|apply eq_reflexivity]]. Qed.
Theorem application G Q p n t l i j(E:derives G(key Q false p n t l i j)):derives G(key(motive Q)false p n t l i j).
Proof. apply or_right,and_intro;[apply and_intro;[apply imp_intro,false_elim;eapply imp_elim;[apply under;apply arithmetic,successor_nonzero|apply here]|apply imp_intro,under;exact E]|apply imp_intro,false_elim;eapply imp_elim;[apply under;apply arithmetic,successor_nonzero|apply here]]. Qed.
End ArithmeticFusedOccurrenceCopyShiftQuery.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftQuery.source.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftQuery.application.
