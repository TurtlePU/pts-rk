(** Read the function's product query from a real application offer, and
    reconstruct the offer on any other actual application whose operator
    has that query. Each operation checks the full operand rank entry. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepSite
 ArithmeticFusedOccurrenceCopyOffers ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyApplicationView
 ArithmeticOccurrenceRouteAlternatives ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp). Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation offers:=ArithmeticFusedOccurrenceCopyOffers.offers. Local Abbreviation cell:=ArithmeticFusedOccurrenceCopyOffers.cell.
Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOffers.args. Local Abbreviation language:=ArithmeticFusedOccurrenceCopyOffers.language.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem read_entry G Q p n x y a b i j d h (M:derives G(ArithmeticRankedRedexCases.model_at(pars p)))
 (right:derives G(ent(pars p)d n y b i h))(O:derives G(offers Q p n(app x y)(stamp j a b))):
 derives G(key Q true p n x a i j).
Proof.
 pose (t:=app x y);pose (l:=stamp j a b).
 pose (offer:=imp_elim _ _ _ O (ArithmeticFusedOccurrenceCopyHead.shape_at G false t x y(eq_reflexivity G _))).
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch (language Q)G true(args p)t l n Zero Zero);[exact offer|];intros K f v mv bounds facts.
 pose (pf:=ren f p).
 change (derives K(cell Q(args pf)(rn f t)(rn f l)(rn f n)Zero Zero v)) in facts;unfold cell,t,l in facts;rewrite ArithmeticBinaryConstructors.binary_rename in facts;unfold stamp in facts;rewrite !ArithmeticCallSyntax.pair_rename in facts.
 pose (node:=and_left _ _ _ facts);pose (query:=and_right _ _ _ facts).
 pose (et:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ (and_left _ _ _ node)).
 pose (el:=ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ node)))).
 pose (mm:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv M).
 pose proof (mv _ right) as rr;unfold ent in rr;rewrite ArithmeticRankedRedexProgram.fact_rename in rr.
 pose (prices:=ArithmeticFusedOccurrenceCopyApplicationView.match_rows K (pars pf)(pars pf)(rn f n)(app(rn f x)(rn f y))(stamp(rn f j)(rn f a)(rn f b))(v 6)(v 7)v
 (rn f d)(rn f n)(rn f x)(rn f y)(rn f a)(rn f b)(rn f i)(rn f j)(rn f h) mm mm node (eq_reflexivity K _)(eq_reflexivity K _)rr).
 unfold key;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 eapply (ArithmeticFusedOccurrenceCopyRequests.move_key K Q true pf(rn f n)(v 0)(v 2)(v 6)(v 7)(rn f x)(rn f a)(rn f i)(rn f j));[apply symmetry;exact et|apply symmetry;exact el|eapply and_left;exact prices|eapply and_right;exact prices|exact query].
Qed.
Theorem read G Q A p q d old s u (S:site G A p q d(op old)s u)
 (O:derives G(offers Q p(s 1)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5)))):
 derives G(key Q true p(s 1)(s 2)(s 4)(s 7)(s 10)).
Proof.
 eapply read_entry;[pose (M:=and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 S));get M|exact (snd(ArithmeticUniformSweepSite.checked S))|exact O].
Qed.
Definition write G Q p d n x y a b g i v h j topflag
 (parent:derives G(ent(pars p)d n (app x y)(stamp g a b)g topflag))
 (left:derives G(ent(pars p)d n x a h j))
 (right:derives G(ent(pars p)d n y b i v))
 (query:derives G(key Q true p n x a i g)):derives G(offers Q p n(app x y)(stamp g a b)).
Proof.
 pose (s:=fun k=>nth k [x;y;a;b;d;v;i;g] Zero).
 pose (rt:=fun k=>ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ k parent).
 pose (lt:=fun k=>ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ k left).
 pose (rr:=fun k=>ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ k right).
 assert (B:forall k,k<8->derives G(Le(s k)(rank p))) by (intros k I;do 8(destruct k as [|k];[first[exact (lt 2)|exact (rr 2)|exact (lt 3)|exact (rr 3)|exact (rr 0)|exact (rr 5)|exact (rr 4)|exact (rt 4)]|]);lia).
 assert (O:derives G(cell Q(args p)(app x y)(stamp g a b)n Zero Zero s)) by (apply and_intro;[apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact right]]|exact query]).
 pose (out:=ArithmeticOccurrenceRouteAlternatives.pack (language Q)G true (args p) _ _ _ _ _ s B O).
 apply imp_intro,under;eapply or_elim;[exact out|apply here|apply here].
Defined.
End ArithmeticFusedOccurrenceCopyPrices.
Print Assumptions ArithmeticFusedOccurrenceCopyPrices.read.
