(** The selected body is processed in the receiver of the original firing
    application. Selection returns the ticket at that application's price. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedReturn Require AtApplication.
From ManuscriptPricedFire Require Frame Exposure.
From ManuscriptPricedGeneration Require Result.
From ManuscriptPositiveRouting Require HitTyping.
From ManuscriptConversionCaller Require Select Packet.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Local Lemma in_world G e a t d W P H K (site:ManuscriptPricedFire.Frame.input G e a t)
 (head:Exposure.exposed G t d) (world:Receiver.worlds G W P H K)
 (room:derives G (Le (Exposure.width e a) W)):
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 pose (generated:=Exposure.received _ _ _ _ _ _ _ _ _ site head world room).
 eapply (ManuscriptPricedGeneration.Result.read _ _ _ _ _ _ _ _ _ generated).
 intros J f m v rows; rewrite AtApplication.result_ren.
 exact (Select.at_rows _ _ _ _ _ _ _ _ _ v (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m site)
   (Exposure.move _ _ _ _ _ m head) (Models.move _ _ _ _ _ _ _ _ _ m world) rows).
Qed.

Local Lemma exposed G e a t d (site:ManuscriptPricedFire.Frame.input G e a t) (head:Exposure.exposed G t d):
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 eapply (Receiver.allocate G (Exposure.width e a)); intros J f m P H K _ _ _ world.
 rewrite AtApplication.result_ren; rewrite Exposure.width_ren in world.
 exact (in_world _ _ _ _ _ _ P H K (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m site)
   (Exposure.move _ _ _ _ _ m head) world (reflexive _ _)).
Qed.

Theorem from_hit G e a t (site:ManuscriptPricedFire.Frame.input G e a t):
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 eapply (Exposure.open_site _ _ _ _ _ site); intros J f m d head.
 rewrite AtApplication.result_ren.
 exact (exposed _ _ _ _ _ (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m site) head).
Qed.
Print Assumptions from_hit.

Theorem packet G e a t (site:ManuscriptPricedFire.Frame.input G e a t):
 derives G(HitTyping.packet e a(t 2)(t 3)(t 4)(t 5)(t 6)(t 7)).
Proof. exact(Packet.join _ _ _ _ site(from_hit _ _ _ _ site)). Qed.
Print Assumptions packet.
