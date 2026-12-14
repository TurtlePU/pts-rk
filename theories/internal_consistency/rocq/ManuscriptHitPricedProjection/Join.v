(** Price and write the very same signed sandwich in the receiving model.
    The left and right selector executions are actual rows. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From AgreementIntegration Require Import AgreementApplicationResult AgreementSymbolicProjection AgreementSelectorPath.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptProjectionCost Require Prices Join.
From ManuscriptPricedJoin Require Key.
From ManuscriptPricedLift Require Profile.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptHitPricedProjection Require Selectors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation Q := Double.ceiling.
Definition side_height g := Storage.steps 67 g.
Definition middle_height g h := Storage.steps 24 (Profile.base (side_height g) h).
Definition height g h := Storage.steps 13 (middle_height g h).
Lemma grow G g h : derives G (Le (Q(side_height g)) (Q(middle_height g h))).
Proof.
 eapply transitive;[apply Double.mono,ArithmeticAdditionCancellation.extend_right|apply Double.bump].
Qed.
Definition write G V H X T R m n s t u v a c g h
 (old:derives G(TypingProgram.model V R m H))(dst:derives G(TypingProgram.model X R m T))
 (room:derives G(Le(tier 3 V)X))
 (L:derives G(row V H n a s u))(A:derives G(Le a (Q(side_height g))))
 (M:derives G(Sites.answer V H (Q(middle_height g h)) n s t))
 (C:derives G(Le c (Q(side_height g))))(N:derives G(row V H n c t v)):
 derives G(Sites.answer X T (Q(height g h)) n u v).
Proof.
 eapply(Sites.take _ _ _ _ _ _ _ _ M);intros J f b mv B law.
 rewrite Sites.answer_ren. pose proof(mv _ L) as l;pose proof(mv _ N) as r;rewrite row_ren in l,r.
 pose proof(mv _ old) as o;pose proof(mv _ dst) as d;rewrite model_ren in o,d.
 pose proof(mv _ room) as space;cbn [rename_formula] in space;rewrite tier_ren in space.
 apply(Sites.put _ _ _ _ _ _ _ (Prices.chain (rn f a) b (rn f c))).
 - change (derives J (Le (Prices.chain (rn f a) b (rn f c)) (Key.cap 13 (middle_height (rn f g)(rn f h))))).
   apply Selectors.composed;[exact(transitive _ _ _ _ (mv _ A) (grow J (rn f g)(rn f h)))|exact B|exact(transitive _ _ _ _ (mv _ C) (grow J (rn f g)(rn f h)))].
 - exact(ManuscriptProjectionCost.Join.write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o d space l law r).
Qed.
Print Assumptions write.
