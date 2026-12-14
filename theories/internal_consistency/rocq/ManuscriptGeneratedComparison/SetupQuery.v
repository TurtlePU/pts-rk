(** The source occurrence tagger and the zero-tag translation table have
    different jobs. Bind them at different indices of the comparison query,
    sharing all six endpoint fields with the measured equality interpreter. *)
From Stdlib Require Import List.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptHeightComparison Require DepthQuery.
From ManuscriptHeightEquality Require Setup Resources.
From ManuscriptFormationHeight Require Depth.
From ManuscriptUntaggedEquality Require Occurrence SourceSeed.
From ManuscriptPassSize Require SourceSlots.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagInductionRules.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTowerSyntax ArithmeticBoundedDigits.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Definition query (e:nat->term)(tagger:term)i:=match i with
 | 0=>e 0 | 1=>e 1 | 2=>tagger | 3=>e 8 | 4=>Occurrence.position e(e 8)
 | 5=>e 14 | 6=>e 13 | 7=>e 12 | S(S(S(S(S(S(S(S j)))))))=>Occurrence.sites e j end.
Lemma same_sites e tagger j : ComparisonQuery.sites(query e tagger)j=Occurrence.sites e j.
Proof. reflexivity. Qed.
Lemma same_digit e tagger r z:ArithmeticBoundedDigits.digitF(query e tagger 5)(query e tagger 6)
 (ComparisonQuery.pos(query e tagger 4)r)z=Conversion.target e r z.
Proof. reflexivity. Qed.
Theorem prepare G e tags earlier seed Z
 (original:derives G(model(e 0)(e 1)(Succ(e 0))))
 (measured:derives G(Depth.model(e 18)(e 19)))
 (source_tags:derives G(SubjectTags.model(Storage.ceiling(e 0))tags))
 (segment:derives G(ArithmeticTowerSyntax.segment(e 11)(e 12)(e 13)(e 14)))
 (extent:derives G(Le(Occurrence.position e(e 8))(e 11)))
 (order:derives G(Le earlier(SourceSlots.source(e 15)(e 10)Zero)))
 (paid:derives G(ArithmeticBoundedDigits.digitF(e 14)(e 13)earlier seed))(width:derives G(Le(e 0)seed))
 (use:forall J f Tag R H v,let selected:=SourceSeed.params(act f e)Tag R H v in
  mv G J f -> derives J(Resources.data selected) ->
  derives J(SubjectTags.model(Storage.ceiling(query selected(rn f tags)0))(query selected(rn f tags)2)) ->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Setup.prepare G e earlier seed Z original measured segment extent order paid width).
 intros J f Tag R H v m ready;apply(use J f Tag R H v m ready).
 pose proof(m _ source_tags)as T;rewrite TagInductionRules.model_ren in T;exact T.
Qed.
Print Assumptions prepare.
