(** A bounded occurrence motive for result-product queries. The parent's original query is answered by the recursive
    edge at its operator, even when the operator is a generated call. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticUniformSweepSite
 ArithmeticUniformSweepWitness ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticLiftedPassInvariant
 ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyOffers ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyMotive.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation origin:=ArithmeticUniformSweepWitness.origin. Local Abbreviation edge:=ArithmeticUniformSweepWitness.edge.
Local Abbreviation offers:=ArithmeticFusedOccurrenceCopyOffers.offers. Local Abbreviation responds:=ArithmeticFusedOccurrenceCopyRequests.responds.
Local Abbreviation tail:=ArithmeticLiftedPassInvariant.tail. Local Abbreviation one:=(Succ Zero).
(** Beta preserves the result classifier. An application created at beta has its own operand classifier. *)
Definition answers Q p n t l u a:=responds Q true p n t l u a.
Definition local Q p n t l:=And(offers Q p n t l)(answers Q p n t l t l).
Definition action A Q (p:fs) d n t l g h:=And(test A p d n t l g h)
 (And(Imp(Eq d Zero)(local Q p n t l))(Imp(Eq d one)(answers Q(tail 3 p)n(p 0)(p 1)t l))).
Lemma answers_ext Q p q n t l u a (H:forall k,p k=q k):answers Q p n t l u a=answers Q q n t l u a.
Proof. unfold answers;rewrite !(ArithmeticFusedOccurrenceCopyRequests.responds_ext _ _ _ q _ _ _ _ _ H);reflexivity. Qed.
Lemma local_ext Q p q n t l (H:forall k,p k=q k):local Q p n t l=local Q q n t l.
Proof. unfold local;rewrite (ArithmeticFusedOccurrenceCopyOffers.offers_ext _ _ q _ _ _ H),(answers_ext _ _ q _ _ _ _ _ H);reflexivity. Qed.
Definition linked A Q:=ArithmeticRankedOccurrenceInduction.Motive (action A Q)
 (fun p d n t l g h=>ltac:(unfold action,local,answers;repeat first[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply ArithmeticFusedOccurrenceCopyOffers.offers_bounded|apply ArithmeticFusedOccurrenceCopyRequests.responds_bounded|apply bounded_eq|apply bounded_and|apply bounded_imp]))
 (fun p q d n t l g h E=>ltac:(unfold action;f_equal;[apply ArithmeticRankedOccurrenceInduction.test_ext;exact E|f_equal;f_equal;[apply local_ext;exact E|rewrite (E 0),(E 1);apply answers_ext;intro k;exact (E(3+k))]]))
 (fun p d n t l g h f=>ltac:(unfold action,local,answers;cbn [rename_formula];rewrite ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticFusedOccurrenceCopyOffers.offers_ren,!ArithmeticFusedOccurrenceCopyRequests.responds_ren;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action,local,answers;cbn [subst_formula];rewrite ArithmeticRankedOccurrenceInduction.test_subst,ArithmeticFusedOccurrenceCopyOffers.offers_sub,!ArithmeticFusedOccurrenceCopyRequests.responds_sub;reflexivity)).
Definition insert G A Q p n t l g h (O:derives G(origin A p n t l g h))(L:derives G(local Q p n t l)):derives G(origin(linked A Q)p n t l g h).
Proof. apply and_intro;[exact O|apply and_intro;[apply imp_intro,under;exact L|apply imp_intro;eapply ArithmeticLiftedPassInvariant.impossible;apply here]]. Defined.
Definition extract G A Q p n t l g h (H:derives G(origin(linked A Q)p n t l g h)):derives G(local Q p n t l).
Proof. eapply imp_elim;[eapply and_left;eapply and_right;exact H|apply eq_reflexivity]. Defined.
Definition insert_edge G A Q p n t l g h u a b (O:derives G(edge A p n t l g h u a b))(L:derives G(answers Q p n t l u a)):derives G(edge(linked A Q)p n t l g h u a b).
Proof. apply and_intro;[exact O|apply and_intro;[apply imp_intro;eapply ArithmeticLiftedPassInvariant.impossible;apply symmetry,here|apply imp_intro,under;exact L]]. Defined.
Definition extract_edge G A Q p n t l g h u a b (H:derives G(edge(linked A Q)p n t l g h u a b)):derives G(answers Q p n t l u a).
Proof. eapply imp_elim;[do 2 eapply and_right;exact H|apply eq_reflexivity]. Defined.
Definition permit G A Q p q (H:derives G(ArithmeticUniformSweepSite.allowed A p q)):derives G(ArithmeticUniformSweepSite.allowed (linked A Q)p q).
Proof. apply and_intro;[exact H|apply and_intro;apply imp_intro;[eapply ArithmeticLiftedPassInvariant.impossible;apply symmetry,here|eapply ArithmeticLiftedPassInvariant.next_impossible;apply symmetry,here]]. Defined.
Definition decorated A Q:=ArithmeticFusedOccurrenceCopySweep.decorated(linked A Q).
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Definition start G A Q p q d k s u (S:site G(decorated A Q)p q d k s u):
 derives G(local Q p (s 1)(ArithmeticRankedRedexCases.source k s)(ArithmeticRankedRedexCases.stamp k s)).
Proof. eapply extract;do 2 eapply and_left;exact (ArithmeticUniformSweepSite.before S). Defined.
Theorem compare G A Q p q d old s r P (S:site G(decorated A Q)p q d(op old)s(r 9))
 (V:derives G(call(decorated A Q)p d old s r))(F:frame G p old s d r P):derives G(ArithmeticUniformSweepBetaSource.align s r).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyOffers.compare G Q (decorated A Q)p q d old s r P);[exact S|exact F|eapply and_left;exact (start _ _ _ _ _ _ _ _ _ S)|].
 eapply extract_edge;do 2 eapply and_left;do 2 eapply and_right;eapply and_left;exact V.
Qed.
End ArithmeticFusedOccurrenceCopyMotive.
Print Assumptions ArithmeticFusedOccurrenceCopyMotive.compare.
