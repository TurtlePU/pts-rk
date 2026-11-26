(** The query relation and the bounded condition certifying its fixed
    observer have different roles. Check the latter once at launch and
    recover it from each actual physical site. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexCases ArithmeticUniformSweepSite ArithmeticUniformSweepWitness ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticFusedSelectedOrigins
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopySweep ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyPolicy.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyDeep.action.
Local Abbreviation lexical:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lexical Q).
Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested lexical Q)Q).
Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed. Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation origin:=ArithmeticUniformSweepWitness.origin.
Local Abbreviation edge:=ArithmeticUniformSweepWitness.edge. Local Abbreviation results:=ArithmeticUniformSweepSite.results. Local Abbreviation step:=ArithmeticUniformSweepWitness.transition.
Local Abbreviation two:=(Succ(Succ Zero)).
Definition action P p d n t l g h:=And(test lexical p d n t l g h)(Imp(Eq d two)(test P p d n t l g h)).
Definition gate P:=ArithmeticRankedOccurrenceInduction.Motive (action P)
 (fun p d n t l g h=>ltac:(apply bounded_and;[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply bounded_imp;[apply bounded_eq|apply ArithmeticRankedOccurrenceInduction.test_bounded]]))
 (fun p q d n t l g h E=>ltac:(unfold action;rewrite !(ArithmeticRankedOccurrenceInduction.test_ext _ p q _ _ _ _ _ _ E);reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [rename_formula];rewrite !ArithmeticRankedOccurrenceInduction.test_rename;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [subst_formula];rewrite !ArithmeticRankedOccurrenceInduction.test_subst;reflexivity)).
Definition base Q P:=ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested(gate P)Q)Q.
Definition observed Q P:=ArithmeticFusedOccurrenceCopyDeep.observed(gate P)Q.
Definition origin_in G P p n t l g h (H:derives G(origin lexical p n t l g h)):derives G(origin(gate P)p n t l g h).
Proof. apply and_intro;[exact H|apply imp_intro;eapply ArithmeticLiftedPassInvariant.impossible;apply here]. Defined.
Definition edge_in G P p n t l g h u a b (H:derives G(edge lexical p n t l g h u a b)):derives G(edge(gate P)p n t l g h u a b).
Proof. apply and_intro;[exact H|apply imp_intro;eapply ArithmeticLiftedPassInvariant.next_impossible;apply here]. Defined.
Definition permit G Q P p q (L:derives G(allowed lexical p q))(H:derives G(allowed P p q))(R:derives G(ArithmeticLiftedPassStorage.ready p q)):
 derives G(allowed(observed Q P)p q).
Proof. apply ArithmeticLiftedPassInvariant.permit;[apply ArithmeticFusedOccurrenceCopySweep.permit,ArithmeticFusedOccurrenceCopyMotive.permit,ArithmeticFusedOccurrenceCopyDeep.permit;apply and_intro;[exact L|apply imp_intro,under;exact H]|exact R]. Defined.
Definition permission G Q P p q d k s u (S:site G(observed Q P)p q d k s u):derives G(allowed P p q).
Proof. eapply imp_elim;[eapply and_right;do 4 eapply and_left;exact (ArithmeticUniformSweepSite.enabled S)|apply eq_reflexivity]. Defined.
Local Ltac remap n H bottom:=lazymatch n with O=>bottom H|S ?k=>apply and_intro;[let J:=constr:(and_left _ _ _ H) in remap k J bottom|exact (and_right _ _ _ H)] end.
Definition forget G Q P p d n t l g h (H:derives G(test(observed Q P)p d n t l g h)):derives G(test(full Q)p d n t l g h).
Proof. let project v:=exact (and_left _ _ _ v) in remap 4 H project. Defined.
Definition open_site G Q P p q d k s u (S:site G(observed Q P)p q d k s u):site G(full Q)p q d k s u.
Proof.
 constructor;[exact (ArithmeticUniformSweepSite.supplied0 S)| |exact (ArithmeticUniformSweepSite.checked S)|exact (ArithmeticUniformSweepSite.clauses S)|exact (ArithmeticUniformSweepSite.cap S)|exact (ArithmeticUniformSweepSite.parent S)| |exact (ArithmeticUniformSweepSite.source_scoped S)|exact (ArithmeticUniformSweepSite.real S)].
 - eapply forget;exact (ArithmeticUniformSweepSite.enabled S).
 - eapply forget;exact (ArithmeticUniformSweepSite.before S).
Defined.
Definition open_payload G Q P p d n t l g h u a b (H:derives G(ArithmeticUniformSweepWitness.payload(observed Q P)p d n t l g h u a b)):
 derives G(ArithmeticUniformSweepWitness.payload(full Q)p d n t l g h u a b).
Proof. apply and_intro;[eapply and_left;exact H|apply and_intro;eapply forget;[eapply and_left|eapply and_right];eapply and_right;exact H]. Defined.
Definition open_results G Q P p d k s x y l r h j (H:derives G(results(observed Q P)p d k s x y l r h j)):
 derives G(results(full Q)p d k s x y l r h j).
Proof. apply and_intro;eapply open_payload;[eapply and_left|eapply and_right];exact H. Defined.
Definition close_origin G Q P p n t l g h (H:derives G(origin(core Q)p n t l g h)):derives G(origin(base Q P)p n t l g h).
Proof. let add v:=exact (origin_in G P p n t l g h v) in remap 2 H add. Defined.
Definition close_edge G Q P p n t l g h u a b (H:derives G(edge(core Q)p n t l g h u a b)):derives G(edge(base Q P)p n t l g h u a b).
Proof. let add v:=exact (edge_in G P p n t l g h u a b v) in remap 2 H add. Defined.
Definition close_step G Q P p n t l g h u a b (H:derives G(step(core Q)p n t l g h u a b)):derives G(step(base Q P)p n t l g h u a b).
Proof. apply and_intro;[apply close_origin;eapply and_left|apply close_edge;eapply and_right];exact H. Defined.
End ArithmeticFusedOccurrenceCopyPolicy.
Print Assumptions ArithmeticFusedOccurrenceCopyPolicy.permission.
