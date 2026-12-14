(** The reachable child has both an erased operand in the fixed donor and
    enough space to type its next lift. The two credit registers may change. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock
 ArithmeticCallBounds ArithmeticOrderDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptDeletionWalk Require Child Invariant Rules.
From ManuscriptDeletionConversion Require Bank.
From ManuscriptDeletionReach Require Request Leaf.
From ManuscriptReachAbstraction Require Body.
From ManuscriptReachJoins Require Same.
From ManuscriptReachOperand Require Guard Template Transfer.
From ManuscriptReachPrice Require Guard Entry.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation held := ManuscriptReachOperand.Guard.at_request.
Local Abbreviation payment := ManuscriptReachPrice.Guard.state.
Local Abbreviation act f := (mapped (rename_term f)).

Definition formula := And Template.formula Entry.formula.
Lemma small : bounded formula.
Proof. apply bounded_and; [apply Template.small|apply Entry.small]. Qed.

Lemma literal p x w : Request.test formula p x w =
 And (held p x w) (payment (p 30) (w 2) (x 0) w).
Proof.
 change (And (Request.test Template.formula p x w) (Request.test Entry.formula p x w) =
   And (held p x w) (payment (p 30) (w 2) (x 0) w)).
 unfold Request.test; rewrite Template.literal, Entry.literal; reflexivity.
Qed.

Lemma stable : Body.stable formula.
Proof. intros p x w d h; rewrite !literal; reflexivity. Qed.

Lemma step : Same.step formula.
Proof.
 intros G p x w y v context same down inputs before. rewrite literal in before |- *.
 apply and_intro.
 - pose proof (and_left _ _ _ before) as held0.
   unfold ManuscriptReachOperand.Guard.at_request in held0 |- *.
   rewrite (same 1 ltac:(lia)), (same 5 ltac:(lia)) in held0; exact held0.
 - apply (Guard.same_child G (p 30) (x 0) (y 0) w v (and_right _ _ _ before)).
   + exact (ArithmeticCallBounds.forget_successor _ _ _ down).
   + intros i member. unfold Guard.kept in member.
     rewrite (same i ltac:(cbn in member; lia)); apply eq_reflexivity.
Qed.

Lemma live C k : Same.live formula C k.
Proof.
 intros G p a w Z ambient ready widths fixed site input use.
 rewrite literal in site. exact (ManuscriptReachOperand.Guard.use G p _ w Z
   ready (and_left _ _ _ site) use).
Qed.
Print Assumptions step.
Print Assumptions live.
