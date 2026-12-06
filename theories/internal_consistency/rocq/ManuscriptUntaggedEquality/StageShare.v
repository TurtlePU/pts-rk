(** Widen a returned family into the common receiving model of its
    parent constructor. Its two independently selected sites stay fixed. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Import Family StagePacket.
From ManuscriptRoundPropagation Require Bank.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R (Succ W) H).

Lemma rebase G W R V H U P S K n x y b
 (old : derives G (raw W R)) (dst : derives G (raw U P))
 (small : derives G (six V H W R)) (large : derives G (six S K U P))
 (rw : derives G (Le W U)) (sw : derives G (Le V S))
 (row : derives G (answer V H b n x y)) : derives G (answer S K S n x y).
Proof.
 eapply Sites.take; [exact row|]. intros J f d m _ D. rewrite answer_ren.
 pose proof (m _ old) as original; pose proof (m _ dst) as target; rewrite model_rename in original, target.
 pose proof (m _ small) as src; pose proof (m _ large) as dest; rewrite TypingViews.model_ren in src, dest.
 pose (incl := ArithmeticModelCarrier.original_included _ _ _ _ _ (m _ rw) original target).
 pose (moved := Bank.copy_fact _ TypingProgram.program _ _ _ _ _ _ _ _ _ _
   (m _ sw) (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (m _ rw)) incl src dest D).
 eapply Sites.put; [exact (Payment.within _ _ _ _ _ 1 moved)|exact moved].
Qed.

Theorem share G e a U P S K n x y
 (dst : derives G (raw U P)) (six_model : derives G (six S K U P))
 (rw : derives G (Le (a 0) U)) (sw : derives G (Le (a 2) S))
 (rows : derives G (StagePacket.state e a n x y)) :
 derives G (family e S K S n x y).
Proof.
 apply Family.introduce; intros J f v l w r m L R.
 pose proof (m _ (and_left _ _ _ rows)) as old; pose proof (m _ dst) as raw_dst.
 rewrite model_rename in old, raw_dst.
 pose (rest := and_right _ _ _ rows).
 pose proof (m _ (and_left _ _ _ rest)) as src; pose proof (m _ six_model) as dest.
 rewrite TypingViews.model_ren in src, dest.
 pose proof (m _ (and_right _ _ _ rest)) as F; rewrite family_ren in F.
 eapply rebase; [exact old|exact raw_dst|exact src|exact dest|exact (m _ rw)|exact (m _ sw)|].
 exact (Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ F L R).
Qed.
Print Assumptions share.
