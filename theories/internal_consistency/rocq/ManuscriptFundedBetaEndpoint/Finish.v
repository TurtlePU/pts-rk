(** Install the chosen four-port beta replay after the two bounded choices:
    the predecessor of the parent clock and the new successor numeral. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedBetaEndpoint Require Incoming Depths.
From ManuscriptFundedBeta Require Site Plan Select WeakBank.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFormationGraph Require CutFrames CutAppView CutBranches CutPlan RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation nt e d n:=(fact(e 6)(Succ(e 5))Natural[d;n]).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition write G mode e v s a ps n g tape w dm j Z
 (input:Incoming.input G mode e v s a ps n g tape w)(h:le G dm(e 7))
 (sn:derives G(nt e dm(Succ(Incoming.value mode w a n))))(pred:derives G(Eq(Succ j)s))
 (out:Incoming.use G mode e v s a ps Z):Site.use G mode e w a(Incoming.value mode w a n)dm Z.
Proof.
 intros J f A B t u l mv picked;apply(out J f mv).
 destruct(Incoming.move _ _ _ _ _ _ _ _ _ _ _ _ _ mv input)as [setup geo ready root fees fit layout num ctx old children].
 rewrite Incoming.value_ren in picked.
 pose(d:=Depths.read _ _ _ _ _ _ _ _ _ setup geo root layout old).
 pose(size:=Depths.small _ _ _ _ _ _ _ root old d).
 pose(sc:=and_left _ _ _ fees);pose(big:=and_left _ _ _(and_right _ _ _ fees)).
 pose(same:=ArithmeticEquality.symmetry _ _ _ (and_left _ _ _(and_right _ _ _ geo))).
 pose proof(mv _ sn)as next;rewrite fact_rename in next;cbn [map rename_term]in next;rewrite Incoming.value_ren in next.
 assert(fits:forall i,i<13->le J((act f w)i)((act f e)0))by(intros;apply fit;lia).
 assert(mfit:le J(Incoming.value mode(act f w)(act f a)(rn f n))((act f e)7)).
 { eapply transitive;[exact size|];eapply transitive;[apply ArithmeticTermTowerBounds.sum_bound;apply reflexive|].
   exact(Depths.stage _ 2 _ _ ltac:(lia) sc). }
 pose(tapes:=right_equality _ _ _ _ same(Depths.stage _ 261 _ _ ltac:(lia) big)).
 exact(Plan.run J mode(act f e)(act f v)(rn f s)(act f w)(act f a)(map(rn f)ps)(rn f tape)_(rn f dm)A B t u l(rn f j)
   ready setup geo same old layout fits num ctx next (mv _ h)mfit (Depths.strict _ _ _ _ _ _ old d)tapes(Depths.context_fee _ _ fees)
   (Depths.stage _ 256 _ _ ltac:(lia) big) children(mv _ pred)picked).
Qed.
Theorem select G mode e v s a ps n g tape w dm j Z
 (input:Incoming.input G mode e v s a ps n g tape w)(h:le G dm(e 7))
 (sn:derives G(nt e dm(Succ(Incoming.value mode w a n))))(pred:derives G(Eq(Succ j)s))
 (out:Incoming.use G mode e v s a ps Z):derives G Z.
Proof.
 pose(use:=write _ _ _ _ _ _ _ _ _ _ _ _ _ _ input h sn pred out).
 destruct input as [setup geo ready root fees fit layout num ctx old children].
 pose(d:=Depths.read _ _ _ _ _ _ _ _ _ setup geo root layout old).
 pose(syn:=and_right _ _ _ layout);pose(trace:=and_left _ _ _ layout).
 pose(sc:=and_left _ _ _ fees);pose(big:=and_left _ _ _(and_right _ _ _ fees)).
 destruct mode.
 - exact(Select.cut G e w a tape(v 6)n _ dm(v 3)Z setup geo trace ltac:(part root) ltac:(part root) old(Depth.alignment d)(Depth.cutoff d)
     num ctx sn(Depths.stage _ 409 _ _ ltac:(lia)sc)(Depths.stage _ 256 _ _ ltac:(lia)big)syn use).
 - pose(act0:=CutAppView.read G true false e w a(v 3)syn).
   exact(WeakBank.run G e w a dm Z setup geo sc(and_right _ _ _(and_right _ _ _ fees))old(Depth.cutoff d)
     (and_right _ _ _(Depth.amount d))num ctx sn ltac:(part act0) ltac:(part act0) ltac:(part act0) use).
Qed.
Print Assumptions select.
