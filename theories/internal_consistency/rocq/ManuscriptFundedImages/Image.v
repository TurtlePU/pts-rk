(** Recovering the live depths suffices to select an image of any scoped source field. *)
From Stdlib Require Import List.
From ManuscriptFundedImages Require Cut Weak Packet.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedSource Require Fees.
From ManuscriptCutOffset Require Actions Mixed.
From ManuscriptFormationGraph Require CutFrames CutSpine CutBranches.
From ManuscriptFundedEntrance Require Original.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionModelRecovery ArithmeticNaturalFunctionality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation old e op xs:=(fact(e 2)(Succ(e 1))op xs).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition depths G mode e w tape seed base g n
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (root:derives G(Original.data e base g))(trace:derives G(CutFrames.traces mode e w tape seed))
 (at_depth:derives G(old e Natural[w 0;n])):Depth.facts G mode e w base n.
Proof. eapply(Depth.from_frame G mode e w tape seed base n setup geo trace);first[exact at_depth|part root]. Qed.
Theorem select G mode e w tape seed base g n t
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fee:derives G(Fees.conditions e))
 (root:derives G(Original.data e base g))(trace:derives G(CutFrames.traces mode e w tape seed))
 (at_depth:derives G(old e Natural[w 0;n]))(scope:derives G(old e Scope[n;t])):
 derives G(Packet.result mode e w (Depth.target mode w base n)t).
Proof.
 pose(d:=depths _ mode e w tape seed base g n setup geo root trace at_depth).
 destruct mode.
 - exact(Cut.select G e w tape seed base g _ t setup geo fee root trace(Depth.crossings d)(Depth.current d)(Depth.cutoff d)
  (two_equal _ _ _ _ _ _ _ _ (Depth.alignment d)(eq_reflexivity _ _)scope)).
 - exact(Weak.select G e w n t setup geo fee(and_right _ _ _(Depth.amount d))(Depth.cutoff d)scope).
Qed.
Theorem agree G mode e n k z t x y
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(kn:derives G(Le k n))
 (scope:derives G(old e Scope[n;t]))(left:derives G(CutSpine.act_term mode e k z t x))
 (right:derives G(CutSpine.act_term mode e k z t y)):derives G(Eq x y).
Proof.
 pose(raw:=and_left _ _ _(and_left _ _ _ setup)).
 destruct mode.
 - exact(ArithmeticSubstitutionModelRecovery.cross_unique _ _ _ _ _ _ _ _ _ _ raw raw left right).
 - assert(table:derives G(Actions.physical e))by part geo.
   exact(Mixed.agree _ _ _ _ _ _ _ _ _ _ _ n k z t x y
    (and_left _ _ _(and_right _ _ _ setup))raw table raw table kn scope left right).
Qed.
Print Assumptions select.
Print Assumptions agree.
