(** The augmented environment carries the fixed bound on the old body in
    slot 33. All deletion and operand services continue to read slots 0--32. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptDeletionWalk Require Services.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionConversion Require Bank.
From ManuscriptReachPrice Require Geometry.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachInduction Require State.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptRetainedRoot Require Fund Coordinates Cuts.
From ManuscriptRetainedChain Require Reached.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedGeneral Require Readback.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition params(p:env) M i:=match i with 33=>M|_=>p i end.
Lemma ambient p M : subst_formula(params p M)Fund.ambient=subst_formula p Fund.ambient.
Proof.
 unfold Fund.ambient,Six.setup;cbn [subst_formula].
 rewrite !Bank.ready_sub,!Six.widths_sub,!Geometry.frame_sub;reflexivity.
Qed.
Lemma service p M a:
 Coordinates.service(params p M)(Layout.coords a)(Layout.request p a)=
 Coordinates.service p(Layout.coords a)(Layout.request p a).
Proof. unfold Coordinates.service;rewrite !State.literal;reflexivity. Qed.

Theorem root G p a M fee (bank:Fund.data G p a fee):
 Reached.site G(params p M)(Layout.coords a)(Layout.request p a).
Proof.
 destruct bank as [fund fixed old row request fits _ _ _ _];constructor.
 - rewrite ambient;exact fund.
 - exact fixed.
 - exact old.
 - exact row.
 - rewrite service;exact request.
 - apply eq_reflexivity.
 - exact fits.
Qed.
Theorem prices G p a M d h (bank:Fund.data G p a(Readback.price d h))
 (paid:Ledger.inputs G a d h)(outputs:Cuts.paid G a(Ledger.payload d h)):
 Step.prices G(params p M)(Layout.coords a)(Layout.request p a)(Double.score d h)h.
Proof.
 destruct outputs as [x y t];constructor.
 - exact(and_intro _ _ _ x(and_intro _ _ _ y t)).
 - eapply transitive;[exact(Ledger.operand_key _ _ _ _ paid)|apply Double.mono,Double.operand].
 - exact(Ledger.body_key _ _ _ _ paid).
 - exact(Fund.trace_room _ _ _ _ bank).
 - exact(Fund.typing_room _ _ _ _ bank).
Qed.
Lemma window G p (fixed:derives G(Services.fixed p)):derives G(Le(p 21)(p 25)).
Proof. eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 32)|exact(Services.receiver G p 11 _ eq_refl fixed)]. Qed.
Print Assumptions root.
Print Assumptions prices.
