(** Remove all normal-source and literal-lambda seeds at an arbitrary
    reached node outside that class. No comparison of product grades
    and no upper bound on the number of intervening edges is needed. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticUniformStampObservers ArithmeticLiftedPassStorage ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticDevelopedQueryFilter ArithmeticDevelopedFilteredPurchase ArithmeticDevelopedFilteredSeeds ArithmeticDevelopedNormalClass ArithmeticDevelopedNormalSupply ArithmeticDevelopedNormalObserver
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFilterHistory.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation cap:=ArithmeticDevelopedNormalObserver.carrier. Local Abbreviation limit:=ArithmeticFusedOccurrenceCopyTreeLive.cap.
Local Abbreviation inc:=ArithmeticDevelopedNormalClass.included. Local Abbreviation bank:=ArithmeticDevelopedNormalObserver.observer.
Local Abbreviation obs:=ArithmeticUniformStampObservers.models. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span. Local Abbreviation laws:=ArithmeticFusedOccurrenceCopyQuerySpan.laws.
Local Abbreviation covers:=ArithmeticDevelopedFilteredSeeds.covers. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation mem:=ArithmeticFiniteComprehension.member.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition remove G Q P p q R Z Y U T i j n t l base large (B:bank G p R Z Y U T)(M:derives G(obs p))(pass:derives G(ready p q))
 (tab:derives G(ArithmeticDevelopedQueryFilter.book(rank p)(cap p)Z base large))(fits:derives G(Le large(limit p)))(source:derives G(covers Q P p(cap p)Z i j))
 (old:derives G(span Q p n t l i j))(neg:derives G(Not(inc(cap p)Z n t l)))(nr:derives G(Le n(rank p)))(tr:derives G(Le t(rank p)))(lr:derives G(Le l(rank p)))
 (candidate:derives G(laws P p base i j)):derives G(mem base(code n t l)).
Proof.
 pose(new:=ArithmeticDevelopedFilteredSeeds.close G Q P p q R Z Y U T base large i j B M pass tab candidate source).
 pose(hit:=ArithmeticFusedOccurrenceCopyQuerySpan.specialize G Q p n t l i j large fits old new).
 pose(choice:=ArithmeticDevelopedQueryFilter.split G(rank p)(cap p)Z base large n t l tab nr tr lr hit).
 eapply or_elim;[exact choice|apply here|apply false_elim;eapply imp_elim;[apply under;exact neg|apply here]].
Qed.
Definition exclude G Q P p q R Z Y U T i j n t l base (B:bank G p R Z Y U T)(M:derives G(obs p))(pass:derives G(ready p q))
 (source:derives G(covers Q P p(cap p)Z i j))(old:derives G(span Q p n t l i j))(neg:derives G(Not(inc(cap p)Z n t l)))
 (nr:derives G(Le n(rank p)))(tr:derives G(Le t(rank p)))(lr:derives G(Le l(rank p)))(candidate:derives G(laws P p base i j)):derives G(mem base(code n t l)).
Proof.
 eapply(ArithmeticDevelopedFilteredPurchase.buy G(rank p)(cap p)Z base);intros J f large m fits tab.
 rewrite ArithmeticFiniteSetActions.member_rename,ArithmeticFusedOccurrenceCopyTree.key_ren.
 rewrite ArithmeticUniformStampObservers.rank_ren,ArithmeticDevelopedNormalSupply.carrier_ren in tab.
 rewrite ArithmeticUniformStampObservers.rank_ren in fits.
 pose proof(m _ M)as mp;rewrite ArithmeticUniformStampObservers.models_ren in mp.
 pose proof(m _ pass)as rp;rewrite ArithmeticLiftedPassStorage.ready_ren in rp.
 pose proof(m _ source)as cut;rewrite ArithmeticDevelopedFilteredSeeds.covers_ren,ArithmeticDevelopedNormalSupply.carrier_ren in cut.
 pose proof(m _ candidate)as ca;rewrite ArithmeticFusedOccurrenceCopyQuerySpan.laws_ren in ca.
 pose proof(m _ old)as prior;rewrite ArithmeticFusedOccurrenceCopyQuerySpan.span_ren in prior.
 pose proof(m _ neg)as out;unfold Not in out;cbn [rename_formula]in out;rewrite ArithmeticDevelopedNormalClass.inc_ren,ArithmeticDevelopedNormalSupply.carrier_ren in out.
 pose proof(m _ nr)as bn;pose proof(m _ tr)as bt;pose proof(m _ lr)as bl;cbn [rename_formula]in bn,bt,bl;rewrite ArithmeticUniformStampObservers.rank_ren in bn,bt,bl.
 exact(remove J Q P(ren f p)(ren f q)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)(rn f i)(rn f j)(rn f n)(rn f t)(rn f l)(rn f base)large
 (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ m B)mp rp tab fits cut prior out bn bt bl ca).
Qed.
Theorem reduce G Q P p q R Z Y U T i j n t l(B:bank G p R Z Y U T)(M:derives G(obs p))(pass:derives G(ready p q))
 (source:derives G(covers Q P p(cap p)Z i j))(old:derives G(span Q p n t l i j))(neg:derives G(Not(inc(cap p)Z n t l)))
 (nr:derives G(Le n(rank p)))(tr:derives G(Le t(rank p)))(lr:derives G(Le l(rank p))):derives G(span P p n t l i j).
Proof.
 apply ArithmeticFusedOccurrenceCopyQuerySpan.introduce;intros J f base m size closed.
 eapply(exclude J Q P(ren f p)(ren f q)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)(rn f i)(rn f j)(rn f n)(rn f t)(rn f l)base(ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ m B)
 ltac:(lift m M ArithmeticUniformStampObservers.models_ren)ltac:(lift m pass ArithmeticLiftedPassStorage.ready_ren)).
 - pose proof(m _ source)as h;rewrite ArithmeticDevelopedFilteredSeeds.covers_ren,ArithmeticDevelopedNormalSupply.carrier_ren in h;exact h.
 - lift m old ArithmeticFusedOccurrenceCopyQuerySpan.span_ren.
 - pose proof(m _ neg)as h;unfold Not in h;cbn [rename_formula]in h;rewrite ArithmeticDevelopedNormalClass.inc_ren,ArithmeticDevelopedNormalSupply.carrier_ren in h;exact h.
 - rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ nr).
 - rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ tr).
 - rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(m _ lr).
 - exact closed.
Qed.
End ArithmeticDevelopedFilterHistory.
Print Assumptions ArithmeticDevelopedFilterHistory.reduce.
