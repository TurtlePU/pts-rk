(** Price and scope an image which has already been selected on the physical tape. *)
From Stdlib Require Import List.
From ManuscriptFundedImages Require Image Packet.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedSource Require Fees.
From ManuscriptCutScope Require Tip.
From ManuscriptCutOffset Require Hidden.
From ManuscriptFundedApplication Require Images.
From ManuscriptFormationGraph Require CutFrames CutSpine CutBranches.
From ManuscriptFundedEntrance Require Original.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticSubstitutionModelRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Theorem from_row G mode e w tape seed base g n m t y
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fee:derives G(Fees.conditions e))
 (root:derives G(Original.data e base g))(trace:derives G(CutFrames.traces mode e w tape seed))
 (at_depth:derives G(fact(e 2)(Succ(e 1))Natural[w 0;n]))(num:derives G(fact(e 6)(Succ(e 5))Natural[w 2;m]))
 (source:derives G(fact(e 2)(Succ(e 1))Scope[n;t]))(actual:derives G(CutSpine.act_term mode e(w 5)(w 4)t y)):
 derives G(And(Le y(e 7))(fact(e 6)(Succ(e 5))Scope[m;y])).
Proof.
 pose(d:=Image.depths _ mode e w tape seed base g n setup geo root trace at_depth).
 pose(eq:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ (and_left _ _ _(and_left _ _ _ setup))(Depth.current d)num).
 assert(kn:derives G(Le(w 5)n)).
 { destruct mode;[eapply right_equality;[apply ArithmeticEquality.symmetry;exact(Depth.alignment d)|apply successor_right]|];exact(Depth.cutoff d). }
 eapply(Packet.read _ _ _ _ _ _ _ (Image.select _ mode e w tape seed base g n t setup geo fee root trace at_depth source)).
 intros J f move z bound action scoped.
 pose proof(move _ setup)as st;rewrite CutBranches.setup_ren in st.
 pose proof(move _ geo)as gm;rewrite Tip.geometry_ren in gm.
 pose proof(move _ source)as src;rewrite fact_rename in src.
 pose proof(move _ actual)as a;rewrite (Images.moved mode e w) in a.
 pose(ident:=Image.agree J mode(act f e)(rn f n)(rn f(w 5))(rn f(w 4))(rn f t)z(rn f y)st gm(move _ kn)src action a).
 cbn [rename_formula];rewrite fact_rename.
 exact(and_intro _ _ _ (left_equality _ _ _ _ ident bound)
  (two_equal _ _ _ _ _ _ _ _ (move _ eq)ident scoped)).
Qed.
Print Assumptions from_row.
