(** The old elimination fixes both the output classifier and the two
    child keys whose allowances pay for this installation. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping Principal RoundBudget.
From ManuscriptReachSetup Require Models.
From ManuscriptOperandWeakening Require Install.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitFamilies Require Cuts.
From ManuscriptPricedReturn Require Site FromSides Judgment Heights Payment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition pool (e a:env) := Heights.pool (e 20)(a 9)(a 10).
Definition result (e a:env) x y := Judgment.judgment(e 6)(e 7)(e 8)(e 9)(a 0)(a 1)(a 2)
 x y(a 14)(a 12)(e 20)(HitTyping.app_cert a).
Lemma result_ren e a x y f : rename_formula f(result e a x y)=
 result(mapped(rename_term f)e)(mapped(rename_term f)a)(rename_term f x)(rename_term f y).
Proof. unfold result;rewrite Judgment.judgment_ren,Principal.cert_ren;reflexivity. Qed.

Theorem from_sides G e a oh ov F L U N x y cf cu count W R V H Z K c T
 W0 R0 V0 H0 B w b o t eb eu
 (models:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (hit:HitTyping.site G e a oh ov F L U N x y cf cu count)
 (src:Models.models G W R V H Z K)
 (child:derives G(CertificateLabels.paired Z K V H (a 0)(a 1)(a 2)c x y T (a 12)))
 (orig:derives G(model W0 R0(Succ W0)))(eqs:derives G(TypingProgram.model V0 R0(Succ W0)H0))
 (left:derives G(Cuts.side V0 H0 W0 R0(a 0) U B T w b))
 (right:derives G(Cuts.side V0 H0 W0 R0(a 0)(a 8)(a 6)(a 14)o t))
 (body:derives G(Edge.tree V0 H0(Succ(a 0))eb b t))(arg:derives G(Edge.tree V0 H0(a 0)eu w o))
 (fields:Install.fit G(Double.ceiling(Payment.inputs(pool e a)))[U;B;a 8;a 6])
 (keys:Install.fit G(Double.ceiling(Payment.erased(pool e a)))[eb;eu])
 (child_price:derives G(Le c(Double.ceiling(Payment.written(pool e a))))):
 derives G(result e a x y).
Proof.
 exact(FromSides.install G W R V H Z K W0 R0 V0 H0 (e 2)(e 3)(e 6)(e 7)(e 8)(e 9)(e 20)
   (a 0)(a 1)(a 2)c x y(a 12)U B T w b(a 8)(a 6)(a 14)o t eb eu(e 20)(HitTyping.app_cert a)(pool e a)
   src orig eqs (Site.destination _ _ models)(Site.rooms _ _ fund)child left right body arg(reflexive _ _)
   (Site.source_key _ _ _ _ _ _ _ _ _ _ _ _ _ _ fund hit)
   (Site.visible _ _ _ _ _ _ _ _ _ _ _ _ _ _ models fund hit W R V H Z K c T src child)
   fields keys child_price(Heights.unit _ _ _ _)(Payment.account _ _ _ _ _ _ _ _ _ _)).
Qed.
Print Assumptions from_sides.
