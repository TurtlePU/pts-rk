(** Publish a selected parent and its edge at the two literal pass outputs. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFactTransport.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveRouting Require HitTyping.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptPricedLift Require Endpoint.
From ManuscriptPassCertificateCost Require Composition Double.
From ManuscriptOuterWalk Require Answer.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Theorem publish G e n D E c s x y T g q t h l r b
 (pair:derives G(HitTyping.pair e n D E q t h T g))
 (first:derives G(erases(e 6)(e 7)n s l))(last:derives G(erases(e 6)(e 7)n t r))
 (signed:derives G(Endpoint.answer(e 6)(e 7)n b l r))
 (key:derives G(Composition.ticket(e 20)c q))(cap:derives G(Composition.ticket(e 20)c b))
 (X:derives G(Eq t x))(Y:derives G(Eq h y)):derives G(Answer.result e n D E c s x y T g).
Proof.
 assert(ty:derives G(typed(e 6)(e 7)n D E q x T g)).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [n;D;E;q;t;T;g]);[|exact(and_left _ _ _ pair)].
   repeat split;first[exact X|apply eq_reflexivity|exact tt]. }
 assert(lab:derives G(CertificateLabels.row(e 8)(e 9)q y)).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [q;h]);[|exact(and_right _ _ _ pair)].
   exact(eq_reflexivity _ _,(Y,tt)). }
 pose(out:=and_intro _ _ _ ty lab).
 pose(code:=transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _)X last).
 eapply(Endpoint.open_answer _ _ _ _ _ _ _ _ signed);intros J f mv ep price row.
 rewrite Answer.result_ren.
 apply(Answer.put _ _ _ _ _ _ _ _ _ _ _ (rn f q)(rn f l)(rn f r)ep).
 pose proof(mv _ out)as p;change(derives J(rename_formula f(CertificateLabels.paired(e 8)(e 9)(e 6)(e 7)n D E q x y T g)))in p;rewrite TypedCap.paired_ren in p.
 pose proof(mv _ first)as fl;pose proof(mv _ code)as fr;rewrite erases_ren in fl,fr.
 exact(and_intro _ _ _ p(and_intro _ _ _ (and_intro _ _ _ fl(and_intro _ _ _ fr row))
   (and_intro _ _ _ (mv _ key)(transitive _ _ _ _ price(mv _ cap))))).
Qed.
