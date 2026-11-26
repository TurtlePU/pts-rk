(** Attach hereditary source information to unary occurrences. The actual
    recursive children give access to the body of a returned lambda and
    to the binary answers at the operand of its caller. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformSweepWitness ArithmeticUniformSweepSite
 ArithmeticUniformSweepChildren ArithmeticRankedSubstitutionNodeData ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticLiftedPassInvariant
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyRequests ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyDeep.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation origin:=ArithmeticUniformSweepWitness.origin. Local Abbreviation edge:=ArithmeticUniformSweepWitness.edge. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation local:=ArithmeticFusedOccurrenceCopyMotive.local. Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Definition action A Q (p:fs)d n t l g h:=And(test A p d n t l g h)(Imp(Eq d Zero)(good Q p n t l)).
Definition nested A Q:=ArithmeticRankedOccurrenceInduction.Motive (action A Q)
 (fun p d n t l g h=>ltac:(apply bounded_and;[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply bounded_imp;[apply bounded_eq|apply ArithmeticFusedOccurrenceCopyTreeLive.good_bounded]]))
 (fun p q d n t l g h E=>ltac:(unfold action;f_equal;[apply ArithmeticRankedOccurrenceInduction.test_ext;exact E|f_equal;apply ArithmeticFusedOccurrenceCopyTreeLive.good_ext;exact E]))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [rename_formula];rewrite ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticFusedOccurrenceCopyTreeLive.good_ren;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [subst_formula];rewrite ArithmeticRankedOccurrenceInduction.test_subst,ArithmeticFusedOccurrenceCopyTreeLive.good_sub;reflexivity)).
Definition observed A Q:=ArithmeticFusedOccurrenceCopyMotive.decorated(nested A Q)Q.
Definition root G A Q p n t l g h (O:derives G(origin(observed A Q)p n t l g h)):derives G(good Q p n t l).
Proof. eapply imp_elim;[eapply and_right;do 3 eapply and_left;exact O|apply eq_reflexivity]. Defined.
Definition install G A Q p n t l g h (O:derives G(origin A p n t l g h))(D:derives G(good Q p n t l)):
 derives G(origin(ArithmeticFusedOccurrenceCopyMotive.linked(nested A Q)Q)p n t l g h).
Proof. apply ArithmeticFusedOccurrenceCopyMotive.insert;[apply and_intro;[exact O|apply imp_intro,under;exact D]|exact (ArithmeticFusedOccurrenceCopyTreeLive.origin _ _ _ _ _ _ D)]. Defined.
Definition edge_in G A Q p n t l g h u a b (O:derives G(edge A p n t l g h u a b)):
 derives G(edge(nested A Q)p n t l g h u a b).
Proof. apply and_intro;[exact O|apply imp_intro;eapply ArithmeticLiftedPassInvariant.impossible;apply symmetry,here]. Defined.
Definition permit G A Q p q (H:derives G(allowed A p q)):derives G(allowed(nested A Q)p q).
Proof. apply and_intro;[exact H|apply imp_intro;eapply ArithmeticLiftedPassInvariant.impossible;apply symmetry,here]. Defined.
Definition start G A Q p q d k s u (S:site G(observed A Q)p q d k s u):
 derives G(good Q p(s 1)(ArithmeticRankedRedexCases.source k s)(ArithmeticRankedRedexCases.stamp k s)).
Proof. eapply root;exact (ArithmeticUniformSweepSite.before S). Defined.
Definition at_body G A Q p d old s r P (V:derives G(call(observed A Q)p d old s r))(F:frame G p old s d r P):
 derives G(local Q p (Succ(s 1))(r 3)(r 11)).
Proof.
 assert (raw:derives G(good Q p (s 1)(binary TLam(r 2)(r 3))(r 4))) by (eapply root;eapply and_left;eapply and_right;eapply and_left;exact V).
 assert (named:derives G(good Q p (s 1)(binary TLam(r 2)(r 3))(bind(s 6)(r 14)(r 10)(r 11)))).
 { eapply ArithmeticFusedOccurrenceCopyTreeLive.change;[apply eq_reflexivity|apply eq_reflexivity|eapply and_left;exact (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F)|exact raw]. }
 pose (children:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p true true (s 1)(r 2)(r 3)(r 10)(r 11)(s 6)(r 14) named).
 eapply ArithmeticFusedOccurrenceCopyTreeLive.origin;eapply and_right;exact children.
Defined.
Definition at_argument G A Q p d old s r (V:derives G(call(observed A Q)p d old s r)):
 derives G(answers Q p(s 1)(s 3)(s 5)(r 6)(r 7)).
Proof. eapply ArithmeticFusedOccurrenceCopyMotive.extract_edge;do 2 eapply and_left;do 2 eapply and_right;eapply and_right;exact V. Defined.
End ArithmeticFusedOccurrenceCopyDeep.
Print Assumptions ArithmeticFusedOccurrenceCopyDeep.at_body.
