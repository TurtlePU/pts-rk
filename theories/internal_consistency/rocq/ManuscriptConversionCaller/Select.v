(** Install the result of the six-rule deletion induction at the original
    application classifier and grade, on the scheduled receiving tables. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require Settings.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPricedReturn Require AtApplication Heights.
From ManuscriptPricedFire Require Frame Exposure Selected.
From ManuscriptPricedFireBody Require Account Input Resume.
From ManuscriptConversionRoot Require Root.
From ManuscriptConversionCaller Require Cost.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Theorem at_rows G e a t d W P H K v (frame:ManuscriptPricedFire.Frame.input G e a t)
 (head:Exposure.exposed G t d) (world:Receiver.worlds G W P H K)
 (got:derives G (Selected.packet e a t d W H K v)) :
 derives G (AtApplication.result e a (t 6) (t 7)).
Proof.
 pose (z:=AtApplication.pool e a); pose (models:=ManuscriptPricedFire.Frame.models frame).
 eapply (ManuscriptConversionRoot.Root.from_link G W P W H W K (e 18) (e 19) (e 16) (e 17) (Succ (e 4))
  (Input.label d) (Input.data a t d v) (Account.operand z) (Account.operator z) _ world
  (and_left _ _ _ got) (and_left _ _ _ (and_right _ _ _ got)) (Settings.phy_raw _ _ models)
  (Settings.phy_pass _ _ models) (Input.fired _ _ _ _ _ v frame head)
  (Input.prices _ _ _ _ _ _ _ _ _ _ world got)).
 intros J f m U R X L Y q dst cut price typed; rewrite AtApplication.result_ren.
 pose proof (m _ got) as packet; rewrite Selected.packet_ren in packet.
 eapply (Resume.install J (act f e) (act f a) (act f t) (act f d) (rn f W) (rn f P)
  (rn f H) (rn f K) (act f v) U R X L Y q (ManuscriptPricedFire.Frame.move _ _ _ _ _ _ m frame)
  (Models.move _ _ _ _ _ _ _ _ _ m world) packet dst cut typed).
 exact (ManuscriptConversionCaller.Cost.selected _ _ _ (Heights.unit _ _ _ _) price).
Qed.
Print Assumptions at_rows.
