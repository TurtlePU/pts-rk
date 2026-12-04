(** Combine independently chosen typed and signed keys at the same old-key allowance. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require ErasureFunctionViews.
From ManuscriptOperandWeakening Require Result.
From ManuscriptPricedReturn Require Judgment.
From ManuscriptPricedLift Require Endpoint.
From ManuscriptPricedSubject Require Result.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptOuterWalk Require Answer.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Theorem join G e n D E old s x y T g l
 (typed:derives G(Judgment.judgment(e 6)(e 7)(e 8)(e 9)n D E x y T g(e 20)old))
 (signed:derives G(ManuscriptPricedSubject.Result.result(e 6)(e 7)n s l x
   (Double.ceiling(Composition.weight(e 20)old)))):
 derives G(Answer.result e n D E old s x y T g).
Proof.
 eapply(Judgment.read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ typed);intros J f m q ticket pair.
 pose proof(m _ signed)as edge;rewrite ManuscriptPricedSubject.Result.result_ren in edge.
 rewrite Answer.result_ren;eapply(ManuscriptPricedSubject.Result.read _ _ _ _ _ _ _ _ _ edge).
 intros I j mv u first last path;rewrite Answer.result_ren.
 pose proof(mv _ pair)as pair';rewrite ManuscriptOperandWeakening.Result.pair_ren in pair'.
 eapply(ManuscriptPricedLift.Endpoint.open_answer _ _ _ _ _ _ _ _ path);intros K h move ep price tree.
 rewrite Answer.result_ren;eapply(Answer.put _ _ _ _ _ _ _ _ _ _ _ (rn h(rn j q)) _ (rn h u) ep).
 pose proof(move _ pair')as row;rewrite ManuscriptOperandWeakening.Result.pair_ren in row.
 pose proof(move _ first)as lo;rewrite ErasureFunctionViews.erases_ren in lo.
 pose proof(move _ last)as hi;rewrite ErasureFunctionViews.erases_ren in hi.
 exact(and_intro _ _ _ row(and_intro _ _ _(and_intro _ _ _ lo(and_intro _ _ _ hi tree))
      (and_intro _ _ _(move _ (mv _ ticket))price))).
Qed.
Print Assumptions join.
