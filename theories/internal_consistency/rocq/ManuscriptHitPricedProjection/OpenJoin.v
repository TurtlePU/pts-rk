(** Signed sandwich with the literal ESym/ETrans certificate and independent physical allowance. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticSuccessorDeductions.
From AgreementIntegration Require Import AgreementApplicationResult AgreementSymbolicProjection AgreementSelectorPath.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptProjectionCost Require Prices SelectorRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
From ManuscriptProjectionCost Require Join.
From ManuscriptHitPricedProjection Require Selectors.
From ManuscriptPricedJoin Require Key.
From ManuscriptPassCertificateCost Require Double.
Local Abbreviation Q0:=Double.ceiling.
Lemma priced G V K L Q R m n s t u v h
 (M:derives G(TypingProgram.model V R m K))(N:derives G(TypingProgram.model L R m Q))(room:derives G(Le(tier 3 V)L))
 (left:derives G(Sites.answer V K (Q0 h) n s u))(mid:derives G(Sites.answer V K (Q0 h) n s t))(right:derives G(Sites.answer V K (Q0 h) n t v)):
 derives G(Sites.answer L Q(Key.cap 13 h)n u v).
Proof.
 eapply(Sites.take _ _ _ _ _ _ _ _ left);intros J f a mv sa ra.
 pose proof(mv _ mid)as mb;pose proof(mv _ right)as rc;rewrite Sites.answer_ren in mb,rc.
 pose proof(mv _ M)as mm;pose proof(mv _ N)as nn;rewrite model_ren in mm,nn.
 pose proof(mv _ room)as fund;cbn [rename_formula]in fund;rewrite tier_ren in fund.
 rewrite Sites.answer_ren.
 eapply(Sites.take _ _ _ _ _ _ _ _ mb);intros I g b mg sb rb.
 pose proof(mg _ rc)as cr;rewrite Sites.answer_ren in cr.
 pose proof(mg _ ra)as ar;unfold Sites.signed in ar;rewrite fact_rename in ar.
 pose proof(mg _ mm)as m1;pose proof(mg _ nn)as n1;rewrite model_ren in m1,n1.
 pose proof(mg _ fund)as q1;cbn[rename_formula]in q1;rewrite tier_ren in q1.
 rewrite Sites.answer_ren.
 eapply(Sites.take _ _ _ _ _ _ _ _ cr);intros C h0 c mh sc r.
 pose proof(mh _ ar)as al;pose proof(mh _ rb)as bm;unfold Sites.signed in al,bm;rewrite fact_rename in al,bm.
 pose proof(mh _ m1)as m2;pose proof(mh _ n1)as n2;rewrite model_ren in m2,n2.
 pose proof(mh _ q1)as q2;cbn[rename_formula]in q2;rewrite tier_ren in q2.
 rewrite Sites.answer_ren.
 apply(Sites.put _ _ _ _ _ _ _ (Prices.chain (rename_term h0 (rename_term g a)) (rename_term h0 b) c));[eapply (Selectors.composed _ _ _ _ (rename_term h0(rename_term g(rename_term f h))));[exact(mh _ (mg _ sa))|exact(mh _ sb)|exact sc]|].
 exact(ManuscriptProjectionCost.Join.write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m2 n2 q2 al bm r).
Qed.
