(** Write the selected conversion using independent donors, then recover
    its exact typing and label rows in the prescribed destination tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptReachSetup Require Models.
From ManuscriptHitCommon Require Receiver Finish Edge.
From ManuscriptOperandWeakening Require Install Conversion Result.
From ManuscriptCompactEntry Require Endpoint.
From ManuscriptPricedReturn Require Shell.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation paired := CertificateLabels.paired.

Theorem write G W R V H L K W0 R0 V0 H0 U P X S Y M n D E c s h T B g l r e z
 (src : Models.models G W R V H L K)
 (orig : derives G (model W0 R0 (Succ W0)))
 (eqs : derives G (TypingProgram.model V0 R0 (Succ W0) H0))
 (dst : Models.models G U P X S Y M)
 (child : derives G (paired L K V H n D E c s h T g))
 (left : derives G (Edge.code V0 H0 n T l)) (right : derives G (Edge.code V0 H0 n B r))
 (signed : derives G (Edge.tree V0 H0 n e l r))
 (fits : Install.fit G z [n;D;E;Shell.key T B c e;s;B;g])
 (ur : le G (Endpoint.width z) U) (xr : le G (Endpoint.width z) X)
 (yr : le G (ArithmeticTermTowerBounds.iterate 30 z) Y) :
 derives G (paired Y M X S n D E (Shell.key T B c e) s h B g).
Proof.
 pose (a := Receiver.seed W V L). pose (b := Add a (Add W0 V0)).
 eapply (Receiver.allocate G (Workspace.price b)); intros J f m P0 S0 M0 _ _ _ scratch.
 rewrite Result.pair_ren, Shell.key_ren.
 pose (here_dst := Models.move _ _ _ _ _ _ _ _ _ m dst).
 pose proof (m _ child) as old; rewrite Result.pair_ren in old.
 pose proof (m _ orig) as raw; rewrite model_rename in raw.
 pose proof (m _ eqs) as joint; rewrite TypingViews.model_ren in joint.
 pose proof (m _ left) as cl; pose proof (m _ right) as cr; pose proof (m _ signed) as path.
 unfold Edge.code in cl,cr; unfold Edge.tree in path; rewrite fact_rename in cl,cr,path.
 pose (orig_room := ArithmeticAdditionCancellation.extend_right G a (Add W0 V0)).
 pose (eq_room := ArithmeticDigitBounds.extend_left G a (Add W0 V0)).
 pose (src_room := Receiver.larger G W V L a b (Receiver.source G W V L) orig_room).
 assert (written : derives J (paired (rn f (Workspace.price b)) M0 (rn f (Workspace.price b)) S0
  (rn f n)(rn f D)(rn f E)(Shell.key (rn f T)(rn f B)(rn f c)(rn f e))
  (rn f s)(rn f h)(rn f B)(rn f g))).
 { eapply (Finish.convert J (rn f b)); [exact (Models.move _ _ _ _ _ _ _ _ _ m src)|exact raw|exact joint|exact scratch|
   exact (Receiver.move _ _ _ _ _ _ _ m src_room)|
   exact (m _ (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G W0 V0) eq_room))|
   exact (m _ (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G W0 V0) eq_room))|
   rewrite Conversion.room_ren; apply reflexive|exact old|exact cl|exact cr|exact path]. }
 pose proof (Conversion.mapped_fit _ _ _ _ _ m fits) as moved_fit.
 cbn [map] in moved_fit; rewrite Shell.key_ren in moved_fit.
 eapply (Endpoint.at_receiver J (rn f z)); [exact (Models.raw scratch)|exact (Models.six scratch)|
  exact (Models.labels scratch)|exact (Models.raw here_dst)|exact (Models.six here_dst)|
  exact (Models.labels here_dst)|exact written|exact moved_fit| | | ].
 - pose proof (m _ ur) as fee; unfold Endpoint.width in fee; cbn [rename_formula] in fee;
   rewrite ArithmeticTermTowerBounds.iterate_rename in fee; exact fee.
 - pose proof (m _ xr) as fee; unfold Endpoint.width in fee; cbn [rename_formula] in fee;
   rewrite ArithmeticTermTowerBounds.iterate_rename in fee; exact fee.
 - pose proof (m _ yr) as fee; cbn [rename_formula] in fee;
   rewrite ArithmeticTermTowerBounds.iterate_rename in fee; exact fee.
Qed.
Print Assumptions write.
