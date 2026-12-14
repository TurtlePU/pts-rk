(** Original rule 11, in both modes, at any visited source occurrence. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedBetaEndpoint Require Incoming Depths Finish.
From ManuscriptFundedBeta Require Numeral.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFormationGraph Require CutFrames CutState CutPlan CutBranches RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation nt e d n:=(fact(e 6)(Succ(e 5))Natural[d;n]).
Local Abbreviation rule:=RuleGraph.beta.
Lemma successor G mode e v s a ps n g tape w j Z
 (input:Incoming.input G mode e v s a ps n g tape w)(edge:derives G(Eq(Succ j)s))
 (out:Incoming.use G mode e v s a ps Z):derives G Z.
Proof.
 pose(copy:=input);destruct copy as [setup geo ready root fees fit ly num ctx old children].
 pose(d:=Depths.read _ _ _ _ _ _ _ _ _ setup geo root ly old).
 pose(size:=Depths.small _ _ _ _ _ _ _ root old d).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 7))(and_left _ _ _(and_right _ _ _ fees))).
 eapply(Numeral.successor G(e 1)(e 7)(e 5)(e 6)(Incoming.value mode w a n)Z size
  (Depths.stage _ 128 _ _ ltac:(lia)(and_left _ _ _ fees))bq(and_left _ _ _(and_left _ _ _ setup))).
 intros J f mv dm paid sn;rewrite Incoming.value_ren in sn.
 exact(Finish.select J mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)(rn f n)(rn f g)(rn f tape)(act f w)dm(rn f j)_
   (Incoming.move _ _ _ _ _ _ _ _ _ _ _ _ _ mv input)paid sn(mv _ edge)(Incoming.next _ _ _ _ _ _ _ _ _ _ mv out)).
Qed.
Lemma choose G mode e v s a ps n g tape w Z
 (input:Incoming.input G mode e v s a ps n g tape w)(out:Incoming.use G mode e v s a ps Z):derives G Z.
Proof.
 pose(copy:=input);destruct copy as [setup geo ready root fees fit ly num ctx old children].
 pose(positive:=Payment.clock _ _ _ _ _ _ _ ready(snd(children 0 ltac:(cbn;lia)))).
 eapply(Payment.open_clock G s Z positive);intros J f j mv edge.
 exact(successor J mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)(rn f n)(rn f g)(rn f tape)(act f w)j _
 (Incoming.move _ _ _ _ _ _ _ _ _ _ _ _ _ mv input)edge(Incoming.next _ _ _ _ _ _ _ _ _ _ mv out)).
Qed.
Theorem at_layout G mode e v s a ps n g tape w m Z
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (ready:derives G(CutState.ready Frame.rel mode e v s))(root:derives G(Original.data e n g))
 (fees:derives G(Incoming.fees e))(fit:forall i,i<19->derives G(Le(w i)(e 0)))
 (trace:derives G(CutFrames.traces mode e w tape(v 6)))
 (syntax:derives G(CutFrames.syntax mode e w(RuleGraph.label rule a)(v 3)))
 (num:derives G(nt e(w 2)m))(ctx:derives G(fact(e 6)(Succ(e 5))Context[m;w 3]))
 (old:derives G(RuleGraph.guard(e 1)(e 2)rule a))
 (rows:CutPlan.source_children G e v ps(RuleGraph.kids rule a))
 (out:Incoming.use G mode e v s a ps Z):derives G Z.
Proof.
 pose(ly:=and_intro _ _ _ trace syntax).
 pose(d:=Depths.read G mode e v w a tape n g setup geo root ly old).
 pose(eq:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ (and_left _ _ _(and_left _ _ _ setup))num(Depth.current d)).
 pose(valid:=two_equal _ _ _ _ _ _ _ _ eq(eq_reflexivity _ _)ctx).
 exact(choose G mode e v s a ps n g tape w Z (Incoming.Input _ _ _ _ _ _ _ _ _ _ _ setup geo ready root fees fit ly
 (Depth.current d)valid old rows)out).
Qed.
Print Assumptions at_layout.
