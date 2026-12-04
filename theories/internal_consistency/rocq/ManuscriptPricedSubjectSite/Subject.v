(** The forward signed witness at a scheduled firing application. Both
    processed children may come from independent typing and label banks. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings.
From ManuscriptPricedReturn Require Site.
From ManuscriptHitSite Require Site.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitPricedStart Require Endpoint Wires.
From ManuscriptPricedReturn Require Heights Payment.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptPricedErasure Require Erasure.
From ManuscriptPricedSubject Require Result Prefix.
From ManuscriptPricedSubjectSite Require Fees Fired Ticket.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation ap:=TypingProgram.ap.
Definition result (e a:RoundLogic.env) l r x:=Result.result(e 6)(e 7)(a 0)
 (ap(a 7)(a 8))(ap l r)x(Fees.budget e a).

Theorem from_hit G e a fn arg oh ov F L U N x y cf cu count ofn oarg l g r v ef eu
 (models:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (hit:HitTyping.site G e a oh ov F L U N x y cf cu count)
 (operator:derives G(Site.child fn(a 0)(a 1)(a 2)ofn F L(HitTyping.product a)(a 13)))
 (operand:derives G(Site.child arg(a 0)(a 1)(a 2)oarg U N(a 5)(a 11)))
 (left:derives G(Edge.rows(e 6)(e 7)(a 0)(a 7)F l g ef))
 (right:derives G(Edge.rows(e 6)(e 7)(a 0)(a 8)U r v eu))
 (fe:derives G(Composition.ticket(e 20)(a 9)ef))
 (ue:derives G(Composition.ticket(e 20)(a 10)eu)):
 derives G(result e a l r x).
Proof.
 pose(z:=Endpoint.height e a).
 pose(raw:=Settings.raw _ _ models);pose(six:=Settings.dest_typing _ _ models).
 pose(old:=and_left _ _ _ (HitTyping.whole _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit)).
 pose(u0:=and_left _ _ _ (HitTyping.operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit)).
 pose(physical:=Fees.physical_room _ _ fund).
 pose(cost:=Fees.charge G e a).
 pose(cap:=Fees.source_room _ _ fund).
 assert(erase:forall s t, derives G(Edge.code(e 6)(e 7)(a 0)s t)->le G s(Q(e 12))->le G t(Q(Fees.side e a))).
 { intros s t row size;eapply transitive;[|apply Double.mono,Payment.code,Heights.unit].
   eapply Erasure.bound;[exact raw|exact six|exact row|].
   exact(transitive _ _ _ _ size(Double.mono _ _ _ (Fees.input_height G e fund a))). }
 pose(lo:=and_left _ _ _ left);pose(ro:=and_left _ _ _ right).
 pose(hi:=and_left _ _ _ (and_right _ _ _ left));pose(ri:=and_left _ _ _ (and_right _ _ _ right)).
 pose(price:=Composition.width G(e 20)(HitTyping.app_cert a)(e 20)(reflexive _ _)
   (ManuscriptPricedReturn.Site.source_key _ _ _ _ _ _ _ _ _ _ _ _ _ _ fund hit)).
 unfold result; eapply Ticket.allow;[|exact cost].
 apply(Fired.signed G(e 2)(e 3)(e 6)(e 7)(e 18)(e 19)(e 16)(e 17)(Succ(e 4))F L U N x y
   (it 768(e 20))(a 0)(a 7)(a 8)l r g v ef eu(Fees.side e a)z
   raw six(Settings.phy_raw _ _ models)(Settings.phy_pass _ _ models)
   (HitTyping.fired _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit)
   lo ro hi ri (and_right _ _ _ (and_right _ _ _ left))(and_right _ _ _ (and_right _ _ _ right))).
 - apply(erase _ _ ro);eapply transitive;[exact(Workspace.field _ _ _ _ _ 4 u0)|exact(ArithmeticTermTowerBounds.increasing 2 G(e 12))].
 - exact(erase _ _ hi(Wires.operator _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ models hit operator)).
 - exact(erase _ _ ri(Wires.operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ models hit operand)).
 - exact(transitive _ _ _ _ fe(Double.mono _ _ _ (Heights.operator _ _ _ _))).
 - exact(transitive _ _ _ _ ue(Double.mono _ _ _ (Heights.operand _ _ _ _))).
 - exact(Fees.raw_room _ _ fund).
 - exact(Fees.six_room _ _ fund).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 old)cap).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4 old)cap).
 - exact physical.
 - eapply transitive;[exact cost|eapply transitive;[exact price|apply ArithmeticTermTowerBounds.height_monotone;lia]].
Qed.
Print Assumptions from_hit.
