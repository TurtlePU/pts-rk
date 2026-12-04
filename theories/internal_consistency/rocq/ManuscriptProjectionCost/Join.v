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
Lemma write G V K L Q R m n s t u v a b c
 (M:derives G(TypingProgram.model V R m K))(N:derives G(TypingProgram.model L R m Q))(room:derives G(Le(tier 3 V)L))
 (left:derives G(row V K n a s u))(mid:derives G(row V K n b s t))(right:derives G(row V K n c t v)):
 derives G(row L Q n(Prices.chain a b c)u v).
Proof.
 pose(le:=transitive _ _ _ _ (tiers G V 0 3 ltac:(lia))room).
 pose(inc:=inclusion _ _ _ _ _ _ _ le M N).
 pose(move:=fun x y e (r:derives G(row V K n e x y))=>SelectorRows.exposed(relocate G L Q V K n x y e le inc r)).
 pose(l:=reverse G V R m L Q n 3 N room 0 _ _ ltac:(lia)(move _ _ _ left)).
 pose(j:=join_at G V R m L Q n 3 N room).
 pose(c1:=j 1 0 _ _ _ ltac:(cbn;lia)(SelectorRows.exposed l)(move _ _ _ mid)).
 pose(c2:=j 2 0 _ _ _ ltac:(cbn;lia)(SelectorRows.exposed c1)(move _ _ _ right)).
 exact(fst(projT2 c2)).
Qed.
Lemma priced G V K L Q R m n s t u v z
 (M:derives G(TypingProgram.model V R m K))(N:derives G(TypingProgram.model L R m Q))(room:derives G(Le(tier 3 V)L))
 (left:derives G(Sites.answer V K z n s u))(mid:derives G(Sites.answer V K z n s t))(right:derives G(Sites.answer V K z n t v)):
 derives G(Sites.answer L Q(it 32 z)n u v).
Proof.
 eapply(Sites.take _ _ _ _ _ _ _ _ left);intros J f a mv sa ra.
 pose proof(mv _ mid)as mb;pose proof(mv _ right)as rc;rewrite Sites.answer_ren in mb,rc.
 pose proof(mv _ M)as mm;pose proof(mv _ N)as nn;rewrite model_ren in mm,nn.
 pose proof(mv _ room)as fund;cbn [rename_formula]in fund;rewrite tier_ren in fund.
 rewrite Sites.answer_ren,ArithmeticTermTowerBounds.iterate_rename.
 eapply(Sites.take _ _ _ _ _ _ _ _ mb);intros I g b mg sb rb.
 pose proof(mg _ rc)as cr;rewrite Sites.answer_ren in cr.
 pose proof(mg _ ra)as ar;unfold Sites.signed in ar;rewrite fact_rename in ar.
 pose proof(mg _ mm)as m1;pose proof(mg _ nn)as n1;rewrite model_ren in m1,n1.
 pose proof(mg _ fund)as q1;cbn[rename_formula]in q1;rewrite tier_ren in q1.
 rewrite Sites.answer_ren,ArithmeticTermTowerBounds.iterate_rename.
 eapply(Sites.take _ _ _ _ _ _ _ _ cr);intros C h c mh sc r.
 pose proof(mh _ ar)as al;pose proof(mh _ rb)as bm;unfold Sites.signed in al,bm;rewrite fact_rename in al,bm.
 pose proof(mh _ m1)as m2;pose proof(mh _ n1)as n2;rewrite model_ren in m2,n2.
 pose proof(mh _ q1)as q2;cbn[rename_formula]in q2;rewrite tier_ren in q2.
 rewrite Sites.answer_ren,ArithmeticTermTowerBounds.iterate_rename.
 apply(Sites.put _ _ _ _ _ _ _ (Prices.chain (rename_term h (rename_term g a)) (rename_term h b) c));[eapply Prices.chain_bound;[exact(mh _ (mg _ sa))|exact(mh _ sb)|exact sc]|].
 exact(write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m2 n2 q2 al bm r).
Qed.
Lemma enlarge G V H n s t x y (le:derives G(Le x y))(a:derives G(Sites.answer V H x n s t)):derives G(Sites.answer V H y n s t).
Proof. eapply(Sites.take _ _ _ _ _ _ _ _ a);intros J f p m b r;rewrite Sites.answer_ren.
 apply(Sites.put _ _ _ _ _ _ _ p (transitive _ _ _ _ b(m _ le)) r). Qed.
Print Assumptions priced.
