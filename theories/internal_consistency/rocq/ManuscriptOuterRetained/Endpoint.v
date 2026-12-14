(** A flag-zero physical application retains its caller's dependent result
    after both processed children and the forward operand equation are read. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require Settings.
From ManuscriptPricedReturn Require AtApplication Heights Payment.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptOuterFamily Require Family.
From ManuscriptOuterRetained Require Site Prices Return.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).

Theorem from_site G e a t(s:Site.input G e a t):derives G(AtApplication.result e a(t 6)(t 7)).
Proof.
 pose(M:=Site.models s).
 pose(cut:=Settings.original G e M _ _ (Site.original(Site.physical_rows s)3 _ _ eq_refl)).
 pose(fields:=Prices.cut_fields G e a t s).
 eapply(Family.from_operator G(e 2)(e 3)(e 6)(e 7)(a 0)(a 1)(a 2)(t 11)(t 2)(a 3)(a 4)(a 5)(a 6)(a 13)
   (a 8)(t 4)(a 14)(t 13)(t 14)(t 15)(AtApplication.pool e a)_
   (Settings.raw G e M)(Settings.dest_typing G e M)(and_left _ _ _(Site.operator s))cut(Site.path s)).
 - apply fields;cbn [In];auto.
 - apply fields;cbn [In];auto.
 - apply fields;cbn [In];auto.
 - exact(Prices.operand_edge G e a t s).
 - exact(Heights.unit _ _ _ _).
 - intros J f mv W R V H T l r ep raw six new_cut cl cr signed tp yp price.
   rewrite AtApplication.result_ren.
   exact(Return.install J(act f e)(act f a)(act f t)W R V H T l r ep
     (Site.move _ _ _ _ _ _ mv s)raw six new_cut cl cr signed tp yp price).
Qed.
Print Assumptions from_site.
