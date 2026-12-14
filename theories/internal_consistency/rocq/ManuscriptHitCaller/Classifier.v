(** Any six-rule typing has a classifier erasure in the specified receiver.
    Equal-width raw and six tables suffice for every level of the induction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptDeletionSeed Require Import SeedRows SeedTyping.
From ManuscriptHitLookup Require State Endpoint.
From ManuscriptHitCaller Require ClassifierWalk CallerCodomain.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma lookup:ClassifierWalk.variable.
Proof.
 intros G p n D E i T F depth fits wf loc.
 pose(fee:=available _ _ 290 ltac:(lia) F).
 pose(found:=ManuscriptHitLookup.Endpoint.from_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (raw _ _ F)(src _ _ F)(dst _ _ F)(six _ _ F)fee fee wf loc).
 eapply(State.read_found _ _ _ _ _ _ found);intros J f m y code;rewrite made_ren.
 pose proof(m _ F)as h;rewrite funded_ren in h.
 exact(SeedRows.write _ _ _ _ y h(m _ depth)(m _ fits)code).
Qed.
Definition at_receiver:=ClassifierWalk.at_receiver lookup.
Definition codomain:=CallerCodomain.from_operator lookup.
Print Assumptions at_receiver.
Print Assumptions codomain.
