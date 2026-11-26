(** An application selects one source query for its actual operator.
    The prices stored with that query are checked on the same application
    stamp and ranked operand. The recursive child must answer that input
    query on its physical output. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticRankedRedexCases ArithmeticRankedRedexProgram
 ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformSweepSite
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyApplicationView
 ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyRequests ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyOffers.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation fields:=ArithmeticFusedOccurrenceCopyApplicationView.fields.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation responds:=ArithmeticFusedOccurrenceCopyRequests.responds.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Definition args (p:fs) k:=match k with 0=>rank p|S i=>p i end.
Definition rest (p:fs) k:=p(S k).
Definition cell Q (p:fs)t l n (_ _:term)(s:fs):=
 And(fields(pars(rest p))t l n (s 6)(s 7)s)(key Q true (rest p)n(s 0)(s 2)(s 6)(s 7)).
Definition language (Q:ArithmeticRankedOccurrenceInduction.motive):ArithmeticOccurrenceRouteAlternatives.language.
Proof.
 refine (ArithmeticOccurrenceRouteAlternatives.Cases (fun _=>8)(fun _=>cell Q) _ _ _ _).
 - intros b p q t l n i j s v E H;unfold cell;rewrite (H 0),(H 2),(H 6),(H 7) by lia;f_equal.
   + apply (ArithmeticOccurrenceRouteAlternatives.body_ext ArithmeticFusedOccurrenceCopyApplicationView.language true);
     [intros [|[|[|k]]];unfold pars,rest,rank;repeat rewrite E;reflexivity|intros k B;apply H;cbn in B;lia].
   + apply ArithmeticRankedOccurrenceInduction.test_ext;intro k;apply E.
 - intros;unfold cell,key;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyApplicationView.fields_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity.
 - intros;unfold cell,key;cbn [subst_formula];rewrite (ArithmeticOccurrenceRouteAlternatives.body_sub ArithmeticFusedOccurrenceCopyApplicationView.language true),ArithmeticRankedOccurrenceInduction.test_subst;reflexivity.
 - intros;apply bounded_and;[apply (ArithmeticOccurrenceRouteAlternatives.body_bounded ArithmeticFusedOccurrenceCopyApplicationView.language true)|apply ArithmeticRankedOccurrenceInduction.test_bounded].
Defined.
Definition offers Q p n t l:=Imp(shape false t)(ArithmeticOccurrenceRouteAlternatives.branch (language Q)true(args p)t l n Zero Zero).
Lemma offers_ren Q p n t l f:rename_formula f(offers Q p n t l)=offers Q(ren f p)(rn f n)(rn f t)(rn f l).
Proof. unfold offers;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren,ArithmeticOccurrenceRouteAlternatives.branch_ren;reflexivity. Qed.
Lemma offers_sub Q p n t l f:subst_formula f(offers Q p n t l)=offers Q(sub f p)(st f n)(st f t)(st f l).
Proof. unfold offers;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_sub,ArithmeticOccurrenceRouteAlternatives.branch_sub;reflexivity. Qed.
Lemma offers_ext Q p q n t l (E:forall k,p k=q k):offers Q p n t l=offers Q q n t l.
Proof. unfold offers;f_equal;apply ArithmeticOccurrenceRouteAlternatives.branch_ext;intros [|k];[unfold args,rank;repeat rewrite E;reflexivity|apply E]. Qed.
Lemma offers_bounded Q p n t l:bounded(offers Q p n t l).
Proof. apply bounded_imp;[apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_eq|apply ArithmeticOccurrenceRouteAlternatives.branch_bounded]. Qed.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition at_input G Q A p q d old s u (S:site G A p q d(op old)s u)
 (tag:derives G(key Q true p (s 1)(s 2)(s 4)(s 7)(s 10))):
 derives G(offers Q p(s 1)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))).
Proof.
 pose (v:=fun k=>nth k [s 2;s 3;s 4;s 5;s 0;s 8;s 7;s 10] Zero).
 pose (top:=and_left _ _ _ (ArithmeticUniformSweepSite.parent S)).
 pose (rt:=fun k=>ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ k top).
 pose (lt:=fun k=>ArithmeticRankedCompactRows.field G (pars p)_ _ _ _ _ _ k (fst(ArithmeticUniformSweepSite.checked S))).
 pose (rr:=fun k=>ArithmeticRankedCompactRows.field G (pars p)_ _ _ _ _ _ k (snd(ArithmeticUniformSweepSite.checked S))).
 assert (B:forall k,k<8->derives G(Le(v k)(rank p))) by (intros k H;do 8(destruct k as [|k];[first[exact (lt 2)|exact (rr 2)|exact (lt 3)|exact (rr 3)|exact (rr 0)|exact (rr 5)|exact (rr 4)|exact (rt 4)]|]);lia).
 assert (C:derives G(cell Q(args p)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))(s 1)Zero Zero v)).
 { apply and_intro;[apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact (snd(ArithmeticUniformSweepSite.checked S))]]|exact tag]. }
 pose (out:=ArithmeticOccurrenceRouteAlternatives.pack (language Q)G true (args p) _ _ _ _ _ v B C).
 apply imp_intro,under;eapply or_elim;[exact out|apply here|apply here].
Qed.
Theorem compare G Q A p q d old s r P (S:site G A p q d(op old)s(r 9))(F:frame G p old s d r P)
 (O:derives G(offers Q p(s 1)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))))
 (R:derives G(responds Q true p (s 1)(s 2)(s 4)(lam(r 2)(r 3))(r 4))):derives G(align s r).
Proof.
 pose (x:=app(s 2)(s 3));pose (l:=stamp(s 10)(s 4)(s 5)).
 pose (offer:=imp_elim _ _ _ O (ArithmeticFusedOccurrenceCopyHead.shape_at G false x (s 2)(s 3)(eq_reflexivity G _))).
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch (language Q) G true (args p) x l (s 1)Zero Zero);[exact offer|].
 intros K f v mv bounds facts.
 pose (pf:=ren f p);pose (sf:=ren f s);pose (rf:=ren f r).
 change (derives K(cell Q(args pf)(rn f x)(rn f l)(rn f(s 1))Zero Zero v)) in facts;unfold cell,x,l in facts;rewrite ArithmeticBinaryConstructors.binary_rename in facts;unfold stamp in facts;rewrite !ArithmeticCallSyntax.pair_rename in facts.
 pose (node:=and_left _ _ _ facts);pose (query:=and_right _ _ _ facts).
 pose (et:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ (and_left _ _ _ node)).
 pose (el:=ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ node)))).
 pose (want:=ArithmeticFusedOccurrenceCopyRequests.move_key K Q true pf (sf 1)(v 0)(v 2)(v 6)(v 7)(sf 2)(sf 4)(v 6)(v 7)
 (symmetry _ _ _ et)(symmetry _ _ _ el)(eq_reflexivity K _)(eq_reflexivity K _) query).
 pose proof (mv _ R) as response;rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren,ArithmeticBinaryConstructors.binary_rename in response.
 pose (ans:=ArithmeticFusedOccurrenceCopyRequests.use K Q true pf (sf 1)(sf 2)(sf 4)(lam(rf 2)(rf 3))(rf 4)(v 6)(v 7)response (bounds 6 ltac:(cbn;lia))(bounds 7 ltac:(cbn;lia)) want).
 pose (read:=imp_elim _ _ _ ans (ArithmeticFusedOccurrenceCopyHead.shape_at K true (lam(rf 2)(rf 3))(rf 2)(rf 3)(eq_reflexivity K _))).
 pose (F0:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ mv F);pose (S0:=ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ mv S).
 pose (M:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F0).
 pose (fn:=ArithmeticFusedOccurrenceCopyInterfaceUse.finish K pf (sf 1)(rf 2)(rf 3)(rf 4)(v 6)(v 7)(rn f d)(sf 1)(sf 6)(rf 10)(rf 11)(rf 12)(rf 13)(rf 14)(rf 15)(rf 16) M read (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F0)).
 pose (prices:=ArithmeticFusedOccurrenceCopyApplicationView.match_rows K (pars pf)(pars pf)(sf 1)(app(sf 2)(sf 3))(stamp(sf 10)(sf 4)(sf 5))(v 6)(v 7)v
 (sf 0)(sf 1)(sf 2)(sf 3)(sf 4)(sf 5)(sf 7)(sf 10)(sf 8) ltac:(get M) ltac:(get M) node (eq_reflexivity K _)(eq_reflexivity K _)(snd(ArithmeticUniformSweepSite.checked S0))).
 apply and_intro;eapply transitivity;[apply symmetry;get prices|get fn|apply symmetry;get prices|get fn].
Qed.
End ArithmeticFusedOccurrenceCopyOffers.
Print Assumptions ArithmeticFusedOccurrenceCopyOffers.compare.
